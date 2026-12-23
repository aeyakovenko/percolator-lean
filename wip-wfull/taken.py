#!/usr/bin/env python3
"""Who is taken over here although they would survive on Hyperliquid (cash + all unpaid gains >= all maintenance)?

Prices, refresh and payments: w271's gains_sim.py. New here: takeovers by pieces, as Takeover.lean (least that makes the
lock full again, fee FEE_BPS of the value, rests under one contract unit go whole), and a closed position keeps its
unpaid gain until the market pays it.
Rules for a takeover of a position whose lock is not full, after the victim was refreshed:
  strict   cash < all maintenance; an unpaid gain protects nothing
  written  Core on the branch core-landing: cash + unpaid gains < all maintenance, OR free + this lock + this position's
           unpaid gain < 3/5 of this maintenance
  hl       cash + unpaid gains < all maintenance only (gains always count)
Keeper `asis`: takes over right after refreshing the victim. Keeper `losers`: first refreshes everybody who has a loss
in a market where the victim has an unpaid gain, then the victim again, then takes over only what still may be taken.
Worlds: `mixed` 200 traders, 2 of 3 markets each, independent prices (w271's). `hedged`: 200 traders, long one market and
short another, prices move together (correlation RHO), the case that cross margin is for.
"""
import random
import sys
from multiprocessing import Pool

import gains_sim as g

U, FEE_BPS, RHO, SLOTS, PERIOD = g.UNIT, 50, 0.95, 20000, 100


def world(kind, rng, ins_pct):
    n = g.TRADERS
    ts = [g.Trader() for _ in range(n)]
    if kind == 'mixed':
        nm, holders = 3, [[], [], []]
        seats = [i for i in range(n) for _ in range(2)]
        rng.shuffle(seats)
        for i in seats:
            m = rng.choice([m for m in range(nm) if all(p.m != m for p in ts[i].pos)])
            ts[i].pos.append(g.Pos(m, 0, g.PRICE0))
            holders[m].append(i)
        for m, hs in enumerate(holders):
            for a, b in zip(hs[::2], hs[1::2]):
                q = rng.randint(1, 20) * U
                for i, sign in ((a, 1), (b, -1)):
                    next(p for p in ts[i].pos if p.m == m).units = sign * q
    else:
        nm = 2
        for a, b in zip(ts[::2], ts[1::2]):
            q = rng.randint(1, 20) * U
            a.pos = [g.Pos(0, q, g.PRICE0), g.Pos(1, -q, g.PRICE0)]
            b.pos = [g.Pos(0, -q, g.PRICE0), g.Pos(1, q, g.PRICE0)]
    oi = [sum(p.units for t in ts for p in t.pos if p.m == m and p.units > 0) for m in range(nm)]
    mks = [g.Market(oi[m] * g.PRICE0 // U * ins_pct // 100 if ins_pct == int(ins_pct) else
                    int(oi[m] * g.PRICE0 // U * ins_pct / 100), 10000) for m in range(nm)]
    for t in ts:
        t.pos = [p for p in t.pos if p.units]
        for p in t.pos:
            p.lock = p.mm(mks[p.m])
        mm = sum(p.lock for p in t.pos)
        t.free = int(mm * g.IM_BPS // g.MM_BPS * 1.05) - mm
    return ts, mks, sum(oi) * g.PRICE0 // U


def run(kind, ins_pct, order, rule, keeper, sigma, seed):
    rng = random.Random(seed)
    ts, mks, notional = world(kind, rng, ins_pct)
    liq = g.Trader()
    liq.free = 10 ** 18
    st = dict(waits=[], broke=0, bad_debt=0, gain_events=0, gain_paid=0)
    n = dict(all=0, alive=0, part=[], money=0, money_alive=0, unpaid=0, hit=set(), hit_alive=set())
    cases = []

    def money():
        return (sum(t.free + sum(p.lock for p in t.pos) for t in ts + [liq]) + sum(mk.cash + mk.ins for mk in mks))
    start = money()

    def may(t, p):
        mm = p.mm(mks[p.m])
        cash = t.free + sum(x.lock for x in t.pos)
        gains = sum(x.unpaid for x in t.pos)
        need = sum(x.mm(mks[x.m]) for x in t.pos)
        if not p.units or p.lock >= mm:
            return False, False
        alive = cash + gains >= need
        own = t.free + p.lock + p.unpaid < mm * 3 // 5
        return {'strict': cash < need, 'written': not alive or own, 'hl': not alive}[rule], alive

    def take(t, slot):
        for p in list(t.pos):
            ok, alive = may(t, p)
            if not ok:
                continue
            if keeper == 'losers':
                markets = {x.m for x in t.pos if x.unpaid}
                for x in ts + [liq]:
                    if x is not t and any(q.m in markets and q.units * (mks[q.m].price - q.entry) < 0 for q in x.pos):
                        g.refresh(x, mks, False, st, slot)
                g.refresh(t, mks, False, st, slot)
                ok, alive = may(t, p)
                if not ok:
                    continue
            mk, mm, had = mks[p.m], p.mm(mks[p.m]), abs(p.units)
            q = min(had, g.up(g.up((mm - p.lock + 6) * 10000, g.MM_BPS - FEE_BPS) * U, mk.price))
            if had - q < U // 100:
                q = had
            value = q * mk.price // U
            fee = min(value * FEE_BPS // 10000, p.lock * q // had)
            sign = 1 if p.units > 0 else -1
            liq.pos.append(g.Pos(p.m, sign * q, mk.price))
            liq.free += fee
            p.lock -= fee
            p.units -= sign * q
            keep = min(p.lock, p.mm(mk))
            t.free += p.lock - keep
            p.lock = keep
            for x in t.pos:
                more = max(0, min(t.free, x.mm(mks[x.m]) - x.lock))
                t.free -= more
                x.lock += more
            n['all'] += 1
            n['money'] += value
            n['hit'].add(id(t))
            if alive:
                n['alive'] += 1
                n['part'].append(q / had)
                n['money_alive'] += value
                n['hit_alive'].add(id(t))
                cases.append({x.m for x in t.pos if x.unpaid})

    common = [0.0]
    for slot in range(1, SLOTS + 1):
        if kind == 'hedged':
            common = [rng.gauss(0, 1)]
        for mk in mks:
            z = rng.gauss(0, 1)
            if kind == 'hedged':
                z = RHO ** .5 * common[0] + (1 - RHO) ** .5 * z
            mk.price = max(1, int(mk.price * (1 + z * sigma / 10000)))
        if slot % PERIOD:
            continue
        # merge the liquidator's positions, which would otherwise slow the model down
        everyone = ts + [liq]
        if order == 'random':
            rng.shuffle(everyone)
        else:
            everyone.sort(key=lambda t: sum(p.units * (mks[p.m].price - p.entry) for p in t.pos), reverse=True)
        cases.clear()
        for t in everyone:
            g.refresh(t, mks, False, st, slot)
            if t is not liq:
                take(t, slot)
        # everybody is settled at this price now: which market still cannot pay all that it owes?
        assert money() == start
        for m, mk in enumerate(mks):
            assert mk.owed == sum(p.unpaid for t in ts + [liq] for p in t.pos if p.m == m)
            assert sum(p.units for t in ts + [liq] for p in t.pos if p.m == m) == 0
        short = {m for m, mk in enumerate(mks) if mk.owed > mk.funds()}
        n['unpaid'] += sum(bool(c & short) for c in cases)
        for t in ts:
            t.pos = [p for p in t.pos if p.units or p.unpaid]
        flat = {}
        for p in liq.pos:
            if not p.unpaid and p.entry == mks[p.m].price:
                key = p.m, p.units > 0
                if key in flat:
                    flat[key].units += p.units
                    flat[key].lock += p.lock
                    continue
                flat[key] = p
            else:
                flat[id(p)] = p
        liq.pos = list(flat.values())
    return dict(all=n['all'], alive=n['alive'], part=n['part'], money=n['money'] / notional,
                money_alive=n['money_alive'] / notional, unpaid=n['unpaid'], hit=len(n['hit']),
                hit_alive=len(n['hit_alive']), bad=st['bad_debt'] / notional)


def one(job):
    return job, run(*job)


if __name__ == '__main__':
    kinds = sys.argv[1].split(',')
    sigmas = [int(x) for x in sys.argv[2].split(',')]
    seeds = range(1, int(sys.argv[3]) + 1)
    keys = [(k, i, o, r, p, s) for k in kinds for s in sigmas for r in ('strict', 'written', 'hl')
            for p in ('asis', 'losers') for i in (0, 0.15, 0.5, 1) for o in ('random', 'worst')
            if not (r == 'hl' and p == 'losers')]
    with Pool(24) as pool:
        res = dict(pool.map(one, [(*k, s) for k in keys for s in seeds], chunksize=1))
    print('world  sig rule    keeper  ins  order  | takeovers  alive-on-HL  share | mean part  | traders hit, alive '
          '(of 200) | value taken % of OI: all, alive | not paid in full | bad debt % of OI')
    for k in keys:
        rs = [res[(*k, s)] for s in seeds]
        tot = lambda f: sum(r[f] for r in rs)
        part = [x for r in rs for x in r['part']]
        a, c = tot('all'), tot('alive')
        print(f'{k[0]:6s} {k[5]:3d} {k[3]:7s} {k[4]:6s} {k[1]:4} {k[2]:6s} | {a/len(rs):8.1f} {c/len(rs):8.1f} '
              f'{c/max(1,a):7.1%} | {g.mean(part) if part else 0:5.2f} | {tot("hit")/len(rs):6.1f} '
              f'{tot("hit_alive")/len(rs):6.1f} | {100*tot("money")/len(rs):7.2f} {100*tot("money_alive")/len(rs):7.2f} | {tot("unpaid"):5d} of {c:5d} | '
              f'{100*tot("bad")/len(rs):.4f}', flush=True)
