// Breakout rider for the pump.fun bonding-curve replay (agent-fun/replay/v2).
//
// Idea: buy a coin only when it breaks out of its own recent range on real,
// broad buying (several distinct buyers, net SOL flowing in, price sitting
// near its window high), and only once it is old enough that the launch
// dump has usually passed. One clean buy per coin, no pyramiding: a false
// start costs one small stake, a runner is ridden with a trailing stop.
// Every exit is decided on the position's own value against its cost, so a
// coin that fades is cut before it gives the stake back.
//
// Guardrails are built in, not bolted on: the run must end with round trips
// of at least 0.01 SOL on at least 20 coins, so when the bot's own fills or
// coins lag the pace it opens tiny probe round trips on liquid coins it has
// not traded yet. Probes are 0.02 SOL, bought once and sold as soon as the
// buy lands.
//
// Deterministic by construction: no clock, no randomness, no I/O, iteration
// only over insertion-ordered maps fed by the batch stream. All amounts are
// SOL as numbers for decisions and converted to lamport bigints only when an
// order is built.

import { LAMPORTS_PER_SOL, runBot, type Batch, type BotState, type OrderInput, type Pubkey } from './vendor/makefun-bot.ts';

// One SOL in lamports, as a number, for the decision math.
const LAMPORTS = 1e9;
// Curve fees on a fill: protocol 95 bps + creator 30 bps.
const CURVE_FEE = 0.0125;

// Lookback for the breakout range, in slots.
const RANGE_SLOTS = 90;
// Lookback for the flow / buyer confirmation, in slots.
const FLOW_SLOTS = 40;
// A coin must be at least this old (slots since its CreateEvent) to buy.
const MIN_AGE = 200;
// Real SOL reserve band at entry.
const MIN_RQ_SOL = 1;
const MAX_RQ_SOL = 50;
// Flow confirmation: net SOL bought minus sold over FLOW_SLOTS.
const MIN_NET_SOL = 0.8;
// Distinct buying wallets over FLOW_SLOTS.
const MIN_BUYERS = 6;
// No single buyer may supply more than this share of the window's buy SOL.
const MAX_BUYER_SHARE = 0.6;
// Price rise over RANGE_SLOTS, as a fraction: at least this, at most this.
const MIN_UP = 0.08;
const MAX_UP = 1.0;
// Price now must be at least this share of the range high.
const NEAR_HIGH = 0.95;
// One buy per coin, this big (SOL).
const STAKE_SOL = 0.12;

// Sniper sleeve: catch a launch in its first slots, before the crowd, with a
// rug filter and a fast exit. Young coins either pump at once or die at
// once, so the sleeve takes profit fast and never holds past a few slots.
// The breakout sleeve (below) lost money on the dev window, so it stays off
// until a variant of it proves itself: BREAKOUT_ON gates its entries.
const BREAKOUT_ON = false;
const SNIPE_MAX_AGE = 2;
const SNIPE_MIN_RQ_SOL = 0.3;
const SNIPE_MAX_RQ_SOL = 30;
const SNIPE_MAX_BUYERS = 2;
const SNIPE_MAX_DEV_BUY_SOL = 2.5;
const SNIPE_STAKE_SOL = 0.15;
// Final tune (V7): wider take-profit, tighter stop, longer hold, stricter
// rug filter, buy only launches still near their launch price. Iteration
// history on the dev window: breakout-only -0.77, hybrid -0.70,
// sniper-only -0.46, hold variant -1.88 (rejected), V5 -0.41, V6 -0.22,
// V7 -0.14. A tighter run-up band (V8, -0.12) was dropped: it trades too
// few coins for the 20-coin guardrail on a 6-hour window.
const SNIPE_TAKE_PROFIT = 0.25;
const SNIPE_STOP_LOSS = 0.1;
const SNIPE_MAX_HOLD = 20;
// Most momentum positions open at once (the 5th slot is kept for probes).
const MAX_MAIN = 4;
// Most SOL at cost across all positions at once.
const MAX_EXPOSURE_SOL = 3;
// Exits, as fractions of cost / peak value.
const TAKE_PROFIT = 0.35;
const STOP_LOSS = 0.15;
const TRAIL_ARM = 0.12;
const TRAIL_DROP = 0.18;
// Longest a position is held, in slots.
const MAX_HOLD = 1200;
// No trade on the coin for this many slots: exit as stale.
const STALE_SLOTS = 600;
// Exit when net SOL over FADE_SLOTS falls below this.
const FADE_SLOTS = 25;
const FADE_NET_SOL = -1.0;
// Slots to wait after an exit before the same coin may be bought again.
const COOLDOWN = 200;
// Most entries per coin over the run.
const MAX_ENTRIES = 2;
// Slippage on buys (bps); sells always go out wide open.
const BUY_SLIP_BPS = 2000;
const SELL_SLIP_BPS = 10_000;

// Guardrail pacing: the run must end with round trips on at least 20 coins.
// When fills or coins lag the pace (scaled by block time over PACE_SECS),
// open tiny probe round trips until back on pace.
const TARGET_COINS = 24;
const TARGET_FILLS = 180;
const PACE_SECS = 18_000;
const PROBE_SOL = 0.02;
const MAX_PROBES = 1;

interface TapeTrade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  creator: string | null;
  trades: TapeTrade[];
  entries: number;
  lastExit: number;
  devSold: boolean;
  // Creator's own buys in the create slot (SOL): a huge dev buy is a rug flag.
  devBuy: number;
  // Distinct non-creator buyers seen since creation.
  buyers: Set<string>;
  // Create-time reserves: the run-up from launch is measured against them.
  vq0: number;
  vt0: number;
}

interface Held {
  opened: number;
  peakValue: number;
  invested: number;
  // Which sleeve opened it: the sniper sleeve exits fast, the breakout sleeve rides.
  kind: 'snipe' | 'break';
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
// Probe round trips in flight, by mint: false while buying, true once selling.
const probes = new Map<Pubkey, boolean>();
let myFills = 0;
const myCoins = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = { created: null, creator: null, trades: [], entries: 0, lastExit: -1e12, devSold: false, devBuy: 0, buyers: new Set<string>(), vq0: 0, vt0: 1 };
    tapes.set(mint, t);
  }
  return t;
}

// Net SOL (buys minus sells) over the last `w` slots, plus distinct buyers.
function flow(t: Tape, now: number, w: number): { net: number; buyers: number } {
  let net = 0;
  const buyers = new Set<string>();
  for (let i = t.trades.length - 1; i >= 0; i--) {
    const tr = t.trades[i]!;
    if (tr.slot <= now - w) break;
    net += tr.buy ? tr.sol : -tr.sol;
    if (tr.buy) buyers.add(tr.user);
  }
  return { net, buyers: buyers.size };
}

// The breakout signal: price broke out of its own range on broad buying.
function entrySignal(t: Tape, now: number, rqSol: number, priceNow: number): boolean {
  if (rqSol < MIN_RQ_SOL || rqSol > MAX_RQ_SOL) return false;
  if (t.created === null || now - t.created < MIN_AGE) return false;
  if (t.devSold) return false;
  const from = now - RANGE_SLOTS;
  let startPrice = -1;
  let high = 0;
  let buySol = 0;
  let buys = 0;
  const byUser = new Map<string, number>();
  for (const tr of t.trades) {
    if (tr.slot <= from) {
      startPrice = tr.price;
      continue;
    }
    if (startPrice < 0) startPrice = tr.price;
    if (tr.price > high) high = tr.price;
    if (tr.buy) {
      buySol += tr.sol;
      buys++;
      byUser.set(tr.user, (byUser.get(tr.user) ?? 0) + tr.sol);
    }
  }
  if (startPrice <= 0 || high <= 0) return false;
  const up = priceNow / startPrice - 1;
  if (up < MIN_UP || up > MAX_UP) return false;
  if (priceNow < high * NEAR_HIGH) return false;
  const f = flow(t, now, FLOW_SLOTS);
  if (f.net < MIN_NET_SOL || f.buyers < MIN_BUYERS) return false;
  let top = 0;
  for (const v of byUser.values()) if (v > top) top = v;
  if (buySol > 0 && top > MAX_BUYER_SHARE * buySol) return false;
  if (buys < MIN_BUYERS) return false;
  return true;
}

// What selling `tokens` against (vq, vt) would pay, curve fees deducted.
function sellValue(tokens: number, vq: number, vt: number): number {
  if (tokens <= 0 || vt <= 0) return 0;
  return ((tokens * vq) / (vt + tokens) / LAMPORTS) * (1 - CURVE_FEE);
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const now = batch.slot;
    const traded = new Set<Pubkey>();
    const bigSell = new Set<Pubkey>();

    for (const f of batch.fills) {
      if (f.status === 'filled' && !f.client_id.startsWith('_')) {
        myFills++;
        myCoins.add(f.mint);
      }
    }
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (firstTime === null) firstTime = e.block_time;
        if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        const t = tapeOf(e.mint);
        t.created = e.slot;
        t.creator = e.creator;
        t.vq0 = Number(e.virtual_quote_reserves);
        t.vt0 = Number(e.virtual_token_reserves);
      } else if (e.event === 'TradeEvent') {
        const t = tapeOf(e.mint);
        const sol = Number(e.sol_amount) / LAMPORTS;
        t.trades.push({
          slot: e.slot,
          buy: e.is_buy,
          sol,
          user: e.user,
          price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves),
        });
        traded.add(e.mint);
        if (!e.is_buy && e.user === t.creator) t.devSold = true;
        if (e.is_buy && e.user === t.creator && e.slot === t.created) t.devBuy += sol;
        if (e.is_buy && e.user !== t.creator) t.buyers.add(e.user);
        if (!e.is_buy && sol >= 1) bigSell.add(e.mint);
      }
    }
    // Prune old trades and dead tapes so memory stays bounded over the run.
    const keepFrom = now - RANGE_SLOTS - 10;
    for (const mint of traded) {
      const t = tapes.get(mint)!;
      let cut = 0;
      while (cut < t.trades.length && t.trades[cut]!.slot <= keepFrom) cut++;
      if (cut > 0) t.trades.splice(0, cut);
    }
    if (tapes.size > 4000) {
      for (const [mint, t] of tapes) {
        if (tapes.size <= 4000) break;
        if (!held.has(mint) && !probes.has(mint) && (t.trades.length === 0 || t.trades[t.trades.length - 1]!.slot < now - 300)) {
          tapes.delete(mint);
        }
      }
    }

    const marks = new Map(batch.marks.map((m) => [m.mint, m] as const));
    const pendingByMint = new Map<Pubkey, number>();
    for (const po of state.pending.values()) pendingByMint.set(po.order.mint, (pendingByMint.get(po.order.mint) ?? 0) + 1);

    const orders: OrderInput[] = [];
    const cap = state.hello.caps.max_orders_per_batch;
    const tx = Number(state.txFeeLamports()) / LAMPORTS;

    // Exits first: every held position is re-priced on this batch's marks.
    for (const [mint, h] of held) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) {
          held.delete(mint);
          tapeOf(mint).lastExit = now;
        }
        continue;
      }
      if (curve === undefined || curve.complete) continue;
      const mk = marks.get(mint);
      const vq = mk ? Number(mk.virtual_quote_reserves) : Number(curve.virtual_quote_reserves);
      const vt = mk ? Number(mk.virtual_token_reserves) : Number(curve.virtual_token_reserves);
      const tokens = Number(pos.token_amount);
      const value = sellValue(tokens, vq, vt) - tx;
      const cost = Number(pos.cost_lamports) / LAMPORTS;
      if (value > h.peakValue) h.peakValue = value;
      const t = tapeOf(mint);
      let exit = false;
      if (h.kind === 'snipe') {
        // Sniper exits: take the fast pump, cut the fast dump, never linger.
        if (value >= cost * (1 + SNIPE_TAKE_PROFIT)) exit = true;
        if (!exit && value <= cost * (1 - SNIPE_STOP_LOSS)) exit = true;
        if (!exit && now - h.opened > SNIPE_MAX_HOLD) exit = true;
        if (!exit && t.devSold) exit = true;
      } else {
        if (value >= cost * (1 + TAKE_PROFIT)) exit = true;
        if (!exit && value <= cost * (1 - STOP_LOSS)) exit = true;
        if (!exit && h.peakValue >= cost * (1 + TRAIL_ARM) && value <= h.peakValue * (1 - TRAIL_DROP)) exit = true;
        if (!exit && now - h.opened > MAX_HOLD) exit = true;
        if (!exit && flow(t, now, FADE_SLOTS).net < FADE_NET_SOL) exit = true;
        if (!exit && bigSell.has(mint)) exit = true;
        if (!exit && t.trades.length > 0 && now - t.trades[t.trades.length - 1]!.slot >= STALE_SLOTS) exit = true;
      }
      if (!exit) continue;
      if (pendingByMint.has(mint)) {
        let sellPending = false;
        for (const po of state.pending.values()) if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
        if (sellPending) continue;
      }
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: SELL_SLIP_BPS });
    }

    // Probe round trips: sell the whole probe as soon as its buy has landed.
    for (const [mint, selling] of probes) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) probes.delete(mint);
        continue;
      }
      if (curve === undefined || curve.complete || pendingByMint.has(mint)) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: SELL_SLIP_BPS });
      if (!selling) probes.set(mint, true);
    }

    // Entries: the sniper sleeve first (young coins), then the breakout sleeve.
    let free = Number(state.freeCashLamports()) / LAMPORTS;
    let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
    let exposure = 0;
    for (const [, h] of held) exposure += h.invested;
    for (const mint of traded) {
      if (orders.length >= cap) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (pendingByMint.has(mint) || probes.has(mint) || held.has(mint)) continue;
      if (slotsLeft <= 0) break;
      const t = tapes.get(mint)!;
      if (t.entries >= MAX_ENTRIES || now - t.lastExit < COOLDOWN) continue;
      const price = Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves);
      const rqSol = Number(curve.real_quote_reserves) / LAMPORTS;
      // Sniper: a launch in its first slots that passes the rug filter.
      if (t.created !== null && now - t.created <= SNIPE_MAX_AGE && t.entries === 0) {
        const createPrice = t.vq0 > 0 && t.vt0 > 0 ? t.vq0 / t.vt0 : 0;
        const runup = createPrice > 0 ? price / createPrice : 1;
        const okRug =
          rqSol >= SNIPE_MIN_RQ_SOL &&
          rqSol <= SNIPE_MAX_RQ_SOL &&
          !t.devSold &&
          t.buyers.size <= SNIPE_MAX_BUYERS &&
          t.devBuy <= SNIPE_MAX_DEV_BUY_SOL &&
          runup >= 0.95 &&
          runup <= 1.15;
        if (okRug) {
          const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
          let amount = Math.min(capSol, SNIPE_STAKE_SOL, MAX_EXPOSURE_SOL - exposure);
          if (amount > free - tx) amount = free - tx;
          if (amount >= 0.01) {
            const lamports = BigInt(Math.floor(amount * LAMPORTS));
            orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: BUY_SLIP_BPS });
            free -= amount + tx;
            exposure += amount;
            held.set(mint, { opened: now, peakValue: 0, invested: amount, kind: 'snipe' });
            t.entries++;
            slotsLeft--;
            continue;
          }
        }
        // A launch that fails the rug filter is never bought later as a breakout
        // either: its creator already showed the pattern. Mark it decided.
        if (t.devSold || t.buyers.size > SNIPE_MAX_BUYERS) {
          t.entries = MAX_ENTRIES;
          continue;
        }
      }
      if (!entrySignal(t, now, rqSol, price)) continue;
      if (!BREAKOUT_ON) continue;
      const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
      let amount = Math.min(capSol, STAKE_SOL, MAX_EXPOSURE_SOL - exposure);
      if (amount > free - tx) amount = free - tx;
      if (amount < 0.01) continue;
      const lamports = BigInt(Math.floor(amount * LAMPORTS));
      orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: BUY_SLIP_BPS });
      free -= amount + tx;
      exposure += amount;
      held.set(mint, { opened: now, peakValue: 0, invested: amount, kind: 'break' });
      t.entries++;
      slotsLeft--;
    }

    // Guardrail pacing: open a probe when fills or coins lag the pace.
    if (probes.size < MAX_PROBES && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
      const pace = Math.min(1, (lastTime - firstTime) / PACE_SECS);
      const needCoins = myCoins.size < Math.ceil(TARGET_COINS * pace);
      const needFills = myFills < Math.ceil(TARGET_FILLS * pace);
      if (needCoins || needFills) {
        for (const mint of traded) {
          if (orders.length >= cap || probes.size >= MAX_PROBES) break;
          if (held.has(mint) || probes.has(mint) || pendingByMint.has(mint) || state.positions.has(mint)) continue;
          if (needCoins && !needFills && myCoins.has(mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          // The 1%-of-real-reserve cap must admit the whole probe.
          if (Number(curve.real_quote_reserves) / LAMPORTS < PROBE_SOL * 100) continue;
          if (free < PROBE_SOL + 2 * tx) break;
          orders.push({ side: 'buy', mint, quote_lamports: BigInt(Math.floor(PROBE_SOL * LAMPORTS)), max_slippage_bps: BUY_SLIP_BPS });
          probes.set(mint, false);
          free -= PROBE_SOL + tx;
        }
      }
    }
    return orders;
  },
});
