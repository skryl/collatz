"""Exact checks for plan 012. Run python3 checks/verify_adaptive.py.

Python 3.9+ standard library. The largest test counts the full 2^41
period by joining tables at 21 and 20 steps.
"""
from bisect import bisect_left
from fractions import Fraction as F
from math import comb


def check(ok):
    if not ok:
        raise AssertionError("adaptive descent check failed")


RATE = F(9659067, 10**7)
EXCESS = F(9993, 10**4)
CUTOFF = 5_000_000


def constants():
    a, b = F(1709000051, 10**9), F(1402309577, 10**9)
    factor, stretch = F(100000009, 10**8), F(10345, 10**4)
    check(a**41 >= 3**20 and b**41 <= 2**20)
    check(1 < b <= min(1 + CUTOFF * (factor - 1), stretch**10))
    rate = (1 + a) / (2 * b)
    check(rate * factor <= RATE and rate * stretch <= EXCESS)
    check(1 + EXCESS * 1500 <= 1500)
    check(1 + EXCESS * 1500 * 1501 <= 1500**2)
    check(1500**2 <= 70000 * 33)
    check(9**127 * CUTOFF < 8 * 10**127)
    check(2 * RATE**20 <= F(999387, 10**6))
    check(F(999387, 10**6)**125 <= F(92625, 10**5))
    check(F(92625, 10**5)**100 * 2**11 < 1)
    print("Rational weights, rounding, sums and power 12511/250000 verified.")


def target(q, r):
    gap = q - r
    return r if CUTOFF * gap <= r else r + 9 * gap // 10


def schedules():
    cases = stages = forced = 0
    for r in [*range(8, 180), CUTOFF-1, CUTOFF, CUTOFF+1,
              2*CUTOFF, 10**15, 2**128, 10**100]:
        for start in [*range(r+1, r+200), 9*r//8, 9*r//8+1, 2*r, 20*r, r*r]:
            q, spent, final = start, 0, 0
            while q > r:
                p = target(q, r)
                check(r <= p < q and 9*q <= 10*p + 9)
                check(q-p <= 1 + r//CUTOFF + (q-r)//10)
                if 8*(q-r) <= r:
                    check(8 * 10**final * (q-r) <= 9**final * r)
                    check(spent + (128-final)*r + 10*(q-r) <= 128 * start)
                    final += 1
                else:
                    check(spent + 128*q <= 128 * start)
                forced += int(p == r and q-r > 1)
                spent += q
                q = p
                stages += 1
            check(q == r and spent <= 128*start and final <= 128)
            cases += 1
    check(forced > 0)
    print(f"{cases} schedules, {stages} stages, {forced} early final drops.")


def endpoint(x, k):
    count = 0
    for _ in range(k):
        count += x & 1
        x = (3*x+1)//2 if x & 1 else x//2
    return x, count


def blocked(q, r):
    """Join T^u(x) = y with T^w(z) = t by counting a cyclic interval."""
    u, w = (q+1)//2, q//2
    m = [3**a for a in range(u+1)]
    inv = [pow(1 << w, -1, mod) for mod in m]
    rows = [[] for _ in m]
    for x in range(1 << u):
        y, a = endpoint(x, u)
        check(0 <= y < m[a])
        rows[a].append((y*inv[a]) % m[a])
    for a, row in enumerate(rows):
        check(len(row) == comb(u, a))
        row.sort()
    limit = 1 << target(q, r)
    low = 0
    while 3**low <= limit:
        low += 1
    total = 0
    for z in range(1 << w):
        t, b = endpoint(z, w)
        check(0 <= t < m[b])
        # y + 3^a i = z + 2^w h. Thus h = (y-z)/2^w mod 3^a,
        # 0 <= h < 3^a and the full endpoint equals t + 3^b h.
        cut = max(0, 1 + (limit-t)//m[b])
        for a in range(max(0, low-b), u+1):
            if cut >= m[a]:
                continue
            row = rows[a]
            left = (z*inv[a] + cut) % m[a]
            right = z*inv[a] % m[a]
            total += bisect_left(row, right) - bisect_left(row, left)
            if left >= right:
                total += len(row)
    # Trading 0 for 2^q changes an endpoint from 0 to 1, both <= limit.
    return total


def stage_checks():
    comparisons = 0
    for q in range(1, 18):
        direct = [endpoint(x, q)[0] for x in range(1, 2**q+1)]
        for r in range(q):
            limit = 1 << target(q, r)
            check(blocked(q, r) == sum(t > limit for t in direct))
            comparisons += 1
    print(f"Two-table count agrees with all {comparisons} direct counts through q = 17.")
    check(4*RATE**39 * EXCESS >= 1 > 4*RATE**40 * EXCESS)
    q, r = 41, 40
    total = blocked(q, r)
    bound = int(4*(1 << q)*RATE**r*EXCESS)
    check(0 < total <= bound < (1 << q))
    print(f"Rank {q} to {r}, {total} endpoints above 2^{r} of {1 << q}.")
    print(f"Theoretical upper count {bound}.")


if __name__ == "__main__":
    constants()
    schedules()
    stage_checks()
