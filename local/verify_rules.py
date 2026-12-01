"""Compare hand-derived zone rules with exact feasibility (witness / exhaustive refutation)
for every valuation multiset of size n in a window.  Usage: verify_rules.py p lo hi nmax"""
import sys, time
from itertools import combinations_with_replacement
from multiprocessing import Pool
from patterns import feasible, rule2, rule_odd

p, lo, hi, nmax = map(int, sys.argv[1:5])


class _TO(Exception):
    pass


def _alarm(sig, frm):
    raise _TO()


def job(V):
    import signal
    r = rule2(V) if p == 2 else rule_odd(p, V)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(20)
    try:
        f = feasible(p, V)
    except _TO:
        f = 'timeout'
    finally:
        signal.alarm(0)
    return V, r, f


if __name__ == '__main__':
    t = time.time()
    tasks = [V for n in range(2, nmax + 1) for V in combinations_with_replacement(range(lo, hi + 1), n)]
    stats = {}
    bad = []
    with Pool(3) as pool:
        for V, r, f in pool.imap_unordered(job, tasks, chunksize=200):
            stats[(r, f)] = stats.get((r, f), 0) + 1
            if f is None or f == "timeout" or r != f:
                bad.append((V, r, f))
    print('p=%d window [%d,%d] n<=%d patterns=%d time=%.1fs' % (p, lo, hi, nmax, len(tasks), time.time() - t))
    print('(rule, exact) counts:', stats)
    print('mismatches/undetermined:', len(bad))
    for b in bad[:40]:
        print('  ', b)
