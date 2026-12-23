#!/usr/bin/env python3
"""Usable money against Hyperliquid's rule under four rules for an UNPAID gain when a trader opens a position.

Model, prices, traders, seeds: w271's gains_sim.py / seeds.py (docs table), unchanged. All rules pay gains in the
same way (all or nothing, pool + insurance that may be lent); they differ only in what an unpaid gain counts for.
  new    an unpaid gain counts nothing (MoreNeedsAll)
  today  Core #342: floor(gain * min(R, owed) / owed), R = what losers have paid in and is not yet paid out; no insurance
  ships  the user's decision of 2026-12-23: floor(gain * min(funds, owed) / owed), funds = R + insurance that may still
         be lent; for every active market
  Hyperliquid counts every gain = 1
`usable` is taken at three moments:
  during the trader opens in the middle of the round, right after their own refresh, whoever was refreshed before them
  plain  as the table of the docs does: nothing happens between the round and the look
  own    the trader's own call refreshes their positions first, so a gain is paid if the market can pay all it owes by now
A second argument L leaves out L % of the traders in every round, at random (a keeper that misses some); only traders who
were refreshed are looked at.
Shares: money that counts / (money + unpaid gains), mean over traders and rounds; `w` only traders whose gain is
unpaid at the look. `counted / funds`: per market and round, everything that winners could count `during` the round, one
after the other, under the rule that ships, over the most funds that the market had in that round; above 1 the same money was counted more than once.
"""
import random
import sys
from multiprocessing import Pool

import gains_sim as g

SEEDS = range(1, 11)
ROWS = (0, 0.15, 0.5, 1)


def credit(p, mk):
    return p.unpaid * min(mk.funds(), mk.owed) // mk.owed if p.unpaid else 0


def shares(t, mks):
    money = t.free + sum(p.lock for p in t.pos)
    gain = sum(p.unpaid for p in t.pos)
    if money + gain <= 0 or not t.pos:
        return None
    paid = sum(p.unpaid for p in t.pos if mks[p.m].owed <= mks[p.m].funds())
    share = sum(p.unpaid * min(mks[p.m].cash, mks[p.m].owed) // mks[p.m].owed for p in t.pos if p.unpaid)
    own = paid + sum(p.unpaid * min(mks[p.m].cash, mks[p.m].owed) // mks[p.m].owed for p in t.pos
                     if p.unpaid and mks[p.m].owed > mks[p.m].funds())
    w = money + gain
    ship = sum(credit(p, mks[p.m]) for p in t.pos)
    return (gain > 0, gain > paid, money / w, (money + share) / w, (money + paid) / w, (money + own) / w,
            (money + ship) / w)


def one(job):
    ins, order, seed, sigma, missed = job
    pick = random.Random(seed + 1000)
    skip = set()
    take = g.takeovers
    looks, during, ratios, tally = [], [], [], {}
    # look at everybody at the same moment as the original: its loop over `traders` reads t.pos right after the round
    real = g.refresh
    state = dict(slot=None, mks=None, people=[])

    def refresh(t, mks, partial, stats, slot):
        if slot != state['slot']:
            if state['slot'] is not None:
                looks.extend(shares(x, mks_before) for x in state['people'] if x.free < 10 ** 17) \
                    if (mks_before := state['mks']) else None
            ratios.extend(c / r for c, r in tally.values() if c and r)
            tally.clear()
            state.update(slot=slot, mks=mks, people=[])
        if missed and t.free < 10 ** 17 and slot < g.SLOTS and pick.random() * 100 < missed:
            skip.add(id(t))
            return
        skip.discard(id(t))
        state['people'].append(t)
        real(t, mks, partial, stats, slot)
        if t.free < 10 ** 17:
            x = shares(t, mks)
            if x:
                during.append(x)
            for p in t.pos:
                mk = mks[p.m]
                c, r = tally.get(p.m, (0, 0))
                tally[p.m] = c + credit(p, mk), max(r, mk.funds())

    def takeovers(t, mks, liquidator, stats):
        if id(t) not in skip:
            take(t, mks, liquidator, stats)

    g.refresh, g.takeovers = refresh, takeovers
    try:
        s, _ = g.run(period=100, order=order, lend_bps=10000, ins_pct=ins, leverage_cover=1.05, partial=False,
                     sigma_bps=sigma, seed=seed)
    finally:
        g.refresh, g.takeovers = real, take
    looks = [x for x in looks if x]
    out = dict(original=g.mean(s['usable']), n=len(looks), once=s['gain_paid'] / s['gain_events'])
    out['over'] = sum(x > 1 for x in ratios) / max(1, len(ratios)), max(ratios, default=0), g.mean(ratios)
    for k, name in ((2, 'new during'), (3, 'today during'), (6, 'ships during')):
        xs, ws = [x[k] for x in during], [x[k] for x in during if x[0]]
        out[name] = (g.mean(xs), g.mean(ws), g.pct(xs, .1), len(ws) / len(xs))
    for k, name in ((2, 'new plain'), (3, 'today plain'), (6, 'ships plain'), (4, 'new own'), (5, 'today own')):
        xs = [x[k] for x in looks]
        ws = [x[k] for x in looks if x[1 if 'own' in name else 0]]
        out[name] = (g.mean(xs), g.mean(ws), g.pct(xs, .1), len(ws) / len(xs))
    return job, out


if __name__ == '__main__':
    sigma = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    missed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    jobs = [(row, order, seed, sigma, missed) for row in ROWS for order in ('random', 'winners-first') for seed in SEEDS]
    with Pool(12) as pool:
        res = pool.map(one, jobs, chunksize=1)
    print(f'sigma {sigma} bps per slot, a round every 100 slots, {missed}% of the traders missed in each')
    for row in ROWS:
        for order in ('random', 'winners-first'):
            rs = [o for j, o in res if j[:2] == (row, order)]
            assert missed or all(abs(o['original'] - o['new plain'][0]) < 1e-3 for o in rs), [
                (o['original'], o['new plain'][0]) for o in rs]
            print(f'insurance {row}% {order}: paid at once {g.mean([o["once"] for o in rs]):.2f}; counted / funds: above 1 in '
                  f'{g.mean([o["over"][0] for o in rs]):.0%} of market rounds, mean {g.mean([o["over"][2] for o in rs]):.2f}, '
                  f'largest {max(o["over"][1] for o in rs):.2f}')
            for name in ('new during', 'today during', 'ships during', 'new plain', 'today plain', 'ships plain', 'new own', 'today own'):
                a = [o[name] for o in rs]
                print(f'   {name:12s} usable {g.mean([x[0] for x in a]):.3f} ({min(x[0] for x in a):.2f}-'
                      f'{max(x[0] for x in a):.2f})  with unpaid gain {g.mean([x[1] for x in a]):.3f}  '
                      f'worst tenth {g.mean([x[2] for x in a]):.3f}  share of looks with unpaid gain '
                      f'{g.mean([x[3] for x in a]):.2f}', flush=True)
