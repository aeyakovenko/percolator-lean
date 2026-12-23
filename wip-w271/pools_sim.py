#!/usr/bin/env python3
"""Two tables from the model in gains_sim.py.

1. Insurance and lendBps against the share of settlements in which a gain is paid at once, and against the share of
   a trader's worth that counts (Hyperliquid counts all of it).
2. A keeper that is late, against a price that moves the whole `maxMoveBps` in one direction at every update: bad
   debt, and insurance that is still lent after everybody was refreshed.
"""
import random

import gains_sim as g


def table():
    print('insurance % of OI, lendBps -> paid at once | usable vs Hyperliquid (winners) | worst 10% of winners')
    for order in ('random', 'winners-first'):
        print(f'-- order={order}, a round every 100 slots, price sigma 10 bps/slot (one round: sigma 1% of price)')
        for ins in (0, 0.3, 1, 3, 10):
            for lend in (2500, 5000, 10000):
                s, _ = g.run(period=100, order=order, lend_bps=lend, ins_pct=ins, leverage_cover=1.05,
                             partial=False, sigma_bps=10)
                w = s['winners']
                print(f"ins={ins:5}% lend={lend // 100:3d}% lendable={ins * lend / 10000:5.2f}% of OI "
                      f"paid_at_once={s['gain_paid'] / s['gain_events']:.3f} "
                      f"usable={g.mean(s['usable']):.3f} ({g.mean(w):.3f}) p10={g.pct(w, .1) if w else 1:.3f}")


def one_sided(move_bps, updates_late, ins_pct, up=True, rounds=12):
    """Every update is a full move. A keeper round comes after every `updates_late + 1` updates. Winners first."""
    mk = g.Market(0, 10000)
    pairs = []
    for _ in range(20):
        a, b = g.Trader(), g.Trader()
        for t, sign in ((a, 1), (b, -1)):
            p = g.Pos(0, sign * 10 * g.UNIT, mk.price)
            p.lock = p.mm(mk)
            t.pos = [p]
            t.free = 0
        pairs += [a, b]
    oi = 200 * g.UNIT
    mk.ins = oi * mk.price // g.UNIT * ins_pct // 100
    stats = dict(waits=[], broke=0, bad_debt=0, taken=0, taken_three_fifths_only=0, gain_events=0, gain_paid=0)
    liquidator = g.Trader()
    liquidator.free = 10 ** 18
    for r in range(rounds):
        for _ in range(updates_late + 1):
            step = mk.price * move_bps // 10000
            mk.price += step if up else -step
        order = sorted(pairs + [liquidator], key=lambda t: sum(p.units * (mk.price - p.entry) for p in t.pos),
                       reverse=True)
        for t in order:
            g.refresh(t, [mk], False, stats, r)
            if t is not liquidator:
                g.takeovers(t, [mk], liquidator, stats)
    for t in sorted(pairs + [liquidator], key=lambda t: sum(p.units * (mk.price - p.entry) for p in t.pos)):
        g.refresh(t, [mk], False, stats, rounds)
    return stats, mk


def keeper():
    move = 90
    print(f'maintenance {g.MM_BPS} bps, every update moves {move} bps one way, winners refreshed first')
    for up in (True, False):
        for late in range(7):
            s, mk = one_sided(move, late, ins_pct=10, up=up)
            print(f"{'up  ' if up else 'down'} updates_missed={late} bad_debt={s['bad_debt'] / g.UNIT:10.2f} "
                  f"broke={s['broke']:3d} taken={s['taken']:3d} insurance_still_lent={mk.lent / g.UNIT:.2f}")


def three_fifths():
    """The largest number of full moves that a position with 3/5 of its maintenance margin survives."""
    for part in (1.0, 0.6):
        for move in (90, 100):
            n = 0
            while (1 + move / 10000) ** (n + 1) - 1 <= part * g.MM_BPS / 10000:
                n += 1
            print(f'lock {part:.0%} of maintenance, move {move} bps: survives {n} updates upwards')


if __name__ == '__main__':
    table()
    keeper()
    three_fifths()


def big_move(move_pct, lendable_pct, pairs=100):
    """One move, winners refreshed first, then the losers one by one, then each winner again: how many winners are
    paid after k of the losers have been refreshed."""
    out = []
    for losers_done in (0, pairs // 2, pairs * 9 // 10, pairs - 1, pairs):
        mk = g.Market(0, 10000)
        traders = []
        for _ in range(pairs):
            for sign in (1, -1):
                t = g.Trader()
                p = g.Pos(0, sign * 10 * g.UNIT, mk.price)
                p.lock = p.mm(mk)
                t.pos, t.free = [p], 10 * p.lock
                traders.append(t)
        mk.ins = pairs * 10 * mk.price * lendable_pct // 100
        mk.price += mk.price * move_pct // 100
        stats = dict(waits=[], broke=0, bad_debt=0, gain_events=0, gain_paid=0)
        winners, losers = traders[::2], traders[1::2]
        for t in winners + losers[:losers_done] + winners:
            g.refresh(t, [mk], False, stats, 0)
        out.append(f'{losers_done:3d}/{pairs} losers: {sum(not t.pos[0].unpaid for t in winners):3d} paid')
    print(f'move {move_pct}%, lendable {lendable_pct}% of OI: ' + ' | '.join(out))


if __name__ == '__main__':
    for lendable in (0, 2, 4, 5):
        big_move(5, lendable)
