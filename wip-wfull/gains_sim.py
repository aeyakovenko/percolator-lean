#!/usr/bin/env python3
"""A model of Core's settle / payGains / refreshAll / fillLocks, to see how long gains stay unpaid.

Money in micro-dollars, contracts in millionths. Losses round up, gains round down, as in Settle.lean.
Model, not the program: one bot round refreshes every portfolio, the price is fixed during a round; no fees, no
funding; a takeover moves the whole position to one rich liquidator; a market with bad debt stays open (the program
would wind it down when its buffer is empty).
Usage: gains_sim.py
"""
import random

UNIT = 10 ** 6
MM_BPS, IM_BPS = 500, 1000
TRADERS, MARKETS, PER_TRADER, SLOTS = 200, 3, 2, 20000
PRICE0 = 100 * UNIT


def up(a, b):
    return -(-a // b)


class Market:
    def __init__(self, insurance, lend_bps):
        self.price = PRICE0
        self.cash = 0
        self.ins = insurance
        self.lent = 0
        self.owed = 0
        self.lend_bps = lend_bps

    def collect(self, money):
        repaid = min(money, self.lent)
        self.ins += repaid
        self.lent -= repaid
        self.cash += money - repaid

    def funds(self):
        limit = (self.ins + self.lent) * self.lend_bps // 10000
        return self.cash + min(self.ins, max(0, limit - self.lent))

    def pay(self, want):
        from_pool = min(want, self.cash)
        self.cash -= from_pool
        self.ins -= want - from_pool
        self.lent += want - from_pool
        self.owed -= want


class Pos:
    def __init__(self, m, units, entry):
        self.m, self.units, self.entry = m, units, entry  # units < 0 is short
        self.unpaid = 0
        self.lock = 0
        self.since = None

    def mm(self, mk):
        return up(up(abs(self.units) * mk.price, UNIT) * MM_BPS, 10000)


class Trader:
    def __init__(self):
        self.free = 0
        self.pos = []


def refresh(t, mks, partial, stats, slot):
    debts = []
    # 1. settle every position against its unpaid gain and its own lock; pay gains; lock at most the margin
    for p in t.pos:
        mk = mks[p.m]
        diff = mk.price - p.entry
        pnl = p.units * diff
        won = pnl // UNIT if pnl > 0 else 0
        lost = up(-pnl, UNIT) if pnl < 0 else 0
        gains = p.unpaid + won
        from_gains = min(lost, gains)
        from_cash = min(lost - from_gains, p.lock)
        mk.owed += won - from_gains
        mk.collect(from_cash)
        p.lock -= from_cash
        p.entry = mk.price
        p.unpaid = gains - from_gains
        debts.append(lost - from_gains - from_cash)
        funds = mk.funds()
        ok = mk.owed <= funds
        if won:
            stats['gain_events'] += 1
            stats['gain_paid'] += ok
        if ok:
            paid = p.unpaid
        elif partial and mk.owed > 0:
            paid = p.unpaid * funds // mk.owed
        else:
            paid = 0
        mk.pay(paid)
        p.unpaid -= paid
        keep = min(p.lock, p.mm(mk))
        t.free += p.lock - keep + paid
        p.lock = keep
    # 2. free money pays debts, in order; what stays unpaid is bad debt
    for p, debt in zip(t.pos, debts):
        paid = min(t.free, debt)
        t.free -= paid
        mks[p.m].collect(paid)
        if debt > paid:
            stats['bad_debt'] += debt - paid
            stats['broke'] += 1
    # 3. fill the locks
    for p in t.pos:
        more = max(0, min(t.free, p.mm(mks[p.m]) - p.lock))
        t.free -= more
        p.lock += more
    for p in t.pos:
        if p.unpaid and p.since is None:
            p.since = slot
        elif not p.unpaid and p.since is not None:
            stats['waits'].append(slot - p.since)
            p.since = None


def takeovers(t, mks, liquidator, stats):
    money = t.free + sum(p.lock for p in t.pos)
    all_mm = sum(p.mm(mks[p.m]) for p in t.pos)
    gains = sum(p.unpaid for p in t.pos)
    for p in list(t.pos):
        mm = p.mm(mks[p.m])
        if p.lock >= mm:
            continue
        whole = money + gains < all_mm
        own = t.free + p.lock + p.unpaid < mm * 3 // 5
        if not (whole or own):
            continue
        stats['taken'] += 1
        if own and not whole:
            stats['taken_three_fifths_only'] += 1
        # the position goes to the liquidator at the mark; its lock and unpaid gain stay with the trader
        liquidator.pos.append(Pos(p.m, p.units, mks[p.m].price))
        t.free += p.lock
        if p.unpaid:
            mks[p.m].owed -= p.unpaid  # the model pays no unpaid gain of a closed position
        t.pos.remove(p)


def run(period, order, lend_bps, ins_pct, leverage_cover, partial, sigma_bps=3, drift_bps=0.0, seed=1):
    rng = random.Random(seed)
    stats = dict(waits=[], broke=0, bad_debt=0, taken=0, taken_three_fifths_only=0, usable=[], winners=[],
                 gain_events=0, gain_paid=0, lent_end=0)
    traders = [Trader() for _ in range(TRADERS)]
    size = {}
    # pairs of one long and one short in each market
    slots_ = [i for i in range(TRADERS) for _ in range(PER_TRADER)]
    rng.shuffle(slots_)
    per_market = [[] for _ in range(MARKETS)]
    for i in slots_:
        free_markets = [m for m in range(MARKETS) if all(p.m != m for p in traders[i].pos)]
        m = rng.choice(free_markets)
        traders[i].pos.append(Pos(m, 0, PRICE0))
        per_market[m].append(i)
    oi = [0] * MARKETS
    for m, holders in enumerate(per_market):
        for a, b in zip(holders[::2], holders[1::2]):
            units = rng.randint(1, 20) * UNIT
            for i, sign in ((a, 1), (b, -1)):
                next(p for p in traders[i].pos if p.m == m).units = sign * units
            oi[m] += units
    mks = [Market(oi[m] * PRICE0 // UNIT * ins_pct // 100, lend_bps) for m in range(MARKETS)]
    for t in traders:
        t.pos = [p for p in t.pos if p.units]
        im = 0
        for p in t.pos:
            p.lock = p.mm(mks[p.m])
            im += p.lock * IM_BPS // MM_BPS
        t.free = int(im * leverage_cover) - sum(p.lock for p in t.pos)
    liquidator = Trader()
    liquidator.free = 10 ** 18
    for slot in range(1, SLOTS + 1):
        for mk in mks:
            mk.price = max(1, int(mk.price * (1 + rng.gauss(drift_bps / 10000, sigma_bps / 10000))))
        if slot % period:
            continue
        everyone = traders + [liquidator]
        if order == 'random':
            rng.shuffle(everyone)
        else:
            def result(t):
                return sum(p.units * (mks[p.m].price - p.entry) for p in t.pos)
            everyone.sort(key=result, reverse=(order == 'winners-first'))
        for t in everyone:
            refresh(t, mks, partial, stats, slot)
            if t is not liquidator:
                takeovers(t, mks, liquidator, stats)
        # just after a round: the share of each trader's worth that counts for opening
        for t in traders:
            money = t.free + sum(p.lock for p in t.pos)
            gain = sum(p.unpaid for p in t.pos)
            if money + gain > 0 and t.pos:
                stats['usable'].append(money / (money + gain))
                if gain:
                    stats['winners'].append(money / (money + gain))
    # everybody is refreshed once more at the last price: insurance that is still lent did not come back
    for t in sorted(traders + [liquidator], key=lambda t: sum(p.units * (mks[p.m].price - p.entry) for p in t.pos)):
        refresh(t, mks, partial, stats, SLOTS)
    stats['lent_end'] = sum(mk.lent for mk in mks)
    # gains still unpaid at the end have waited at least this long
    open_waits = [SLOTS - p.since for t in traders for p in t.pos if p.since is not None]
    return stats, open_waits


def pct(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))] if xs else 0


def mean(xs):
    return sum(xs) / len(xs) if xs else 1.0


def line(label, **kw):
    s, still = run(**kw)
    waits = s['waits'] + still
    print(f"{label:52s} waits={len(waits):6d} med={pct(waits, .5):6d} p90={pct(waits, .9):6d} "
          f"open_at_end={len(still):4d} usable={mean(s['usable']):.3f} with_gain={mean(s['winners']):.3f} "
          f"share_of_samples_with_unpaid={len(s['winners']) / max(1, len(s['usable'])):.2f} "
          f"taken={s['taken']:4d} by_3/5_only={s['taken_three_fifths_only']:4d} broke={s['broke']:3d}", flush=True)


if __name__ == '__main__':
    base = dict(period=100, order='random', lend_bps=0, ins_pct=0, leverage_cover=1.5)
    for partial in (False, True):
        print('== PART PAYMENT (comparison only)' if partial else '== TODAY: all or nothing')
        for order in ('losers-first', 'random', 'winners-first'):
            line(f'order={order}', **{**base, 'order': order, 'partial': partial})
        for period in (10, 1000):
            line(f'period={period}', **{**base, 'period': period, 'partial': partial})
        for ins, lend in ((1, 5000), (1, 10000), (5, 10000)):
            line(f'insurance={ins}% of OI, lend={lend / 100:.0f}%', **{**base, 'ins_pct': ins, 'lend_bps': lend,
                                                                      'partial': partial})
        line('max leverage (money = 1.05 IM)', **{**base, 'leverage_cover': 1.05, 'partial': partial})
        line('max leverage, volatile (sigma 10 bps/slot)', **{**base, 'leverage_cover': 1.05, 'partial': partial},
             sigma_bps=10)
        for order in ('random', 'winners-first'):
            line(f'trend +0.5 bps/slot, max leverage, {order}', order=order, drift_bps=0.5,
                 **{k: v for k, v in {**base, 'leverage_cover': 1.05, 'partial': partial}.items() if k != 'order'})
        line('volatile, max leverage, winners-first', **{**base, 'order': 'winners-first', 'leverage_cover': 1.05,
                                                         'partial': partial}, sigma_bps=10)
