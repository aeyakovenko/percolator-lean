#!/usr/bin/env python3
"""The table for docs: lendable insurance against paid gains, the lowest and highest of ten seeds."""
from multiprocessing import Pool

import gains_sim as g

ROWS = (0, 0.15, 0.3, 0.5, 1, 1.5, 3, 5)


def one(job):
    lendable, order, seed = job
    s, _ = g.run(period=100, order=order, lend_bps=10000, ins_pct=lendable, leverage_cover=1.05, partial=False,
                 sigma_bps=10, seed=seed)
    return job, s['gain_paid'] / s['gain_events'], g.mean(s['usable'])


if __name__ == '__main__':
    jobs = [(row, order, seed) for row in ROWS for order in ('random', 'winners-first') for seed in range(1, 11)]
    with Pool(16) as pool:
        results = pool.map(one, jobs)
    for row in ROWS:
        cells = []
        for order in ('random', 'winners-first'):
            for k in (1, 2):
                xs = [r[k] for r in results if r[0][:2] == (row, order)]
                cells.append(f'{min(xs):.2f}-{max(xs):.2f}')
        print(f'{row}% | ' + ' | '.join(cells), flush=True)
