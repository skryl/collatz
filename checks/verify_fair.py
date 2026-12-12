#!/usr/bin/env python3
"""Cross-check the two-path kernel and finite family against actual starts.

This uses integer multiplicities throughout. A complete binary tree of
depth n has exactly 2**n leaves. See formal/Collatz/PairLifting.lean and
BlockLifting.lean for the corresponding proofs.
"""

from collections import Counter


def shortcut(x):
    return (3 * x + 1 if x % 2 else x) // 2


def trajectory(x, n, count=0):
    for _ in range(n):
        count += x % 2
        x = shortcut(x)
    return count, x


def pair_step(k, c, odd):
    if c % 2 == 0:
        return k, (3 * c + 1 - 3**k) // 2 if odd else c // 2
    if not odd:
        return k + 1, (3 * c + 1) // 2
    if k:
        return k - 1, (c - 3 ** (k - 1)) // 2
    return 1, (1 - 3 * c) // 2


def canonical(k, c):
    # Actual trajectories do not carry the old ordering at ties.
    return k, abs(c) if k == 0 else c


def ordered_gap(x, y):
    (p, a), (q, b) = sorted((x, y))
    return canonical(q - p, b - 3 ** (q - p) * a)


def check_pairs():
    leaves = comparisons = 0
    for k in range(6):
        for c in range(-19, 20):
            for p in (0, 3):
                a = 23 + p
                b = 3**k * a + c
                law = Counter({(k, c): 1})
                for n in range(10):
                    observed = Counter(
                        ordered_gap(
                            trajectory(a + 3**p * t, n, p),
                            trajectory(b + 3 ** (p + k) * t, n, p + k),
                        )
                        for t in range(2**n)
                    )
                    predicted = Counter()
                    next_law = Counter()
                    for s, mult in law.items():
                        predicted[canonical(*s)] += mult
                        for bit in (0, 1):
                            next_law[pair_step(*s, bit)] += mult
                    assert observed == predicted, (k, c, p, n)
                    comparisons += 1
                    leaves += 2**n
                    law = next_law
    print(f"Pair laws checked: {comparisons} distributions, {leaves} leaves")


def next_point(point, bit):
    q, x = point
    y = x + bit * 3**q
    return q + y % 2, shortcut(y)


def check_blocks():
    comparisons = 0
    widths = (0, 1, 2, 3, 4, 7, 8, 13, 16)
    print("Merged positive anchors by shortcut depth")
    print("depth total", *(f"D={d}" for d in widths))
    for n in range(12):
        counts = []
        for d in widths:
            merged = 0
            for a in range(1, 2**n + 1):
                family = {(0, 1 + j) for j in range(d)}
                for i in range(n):
                    bit = ((a - 1) >> i) & 1
                    child = {next_point(u, bit) for u in family}
                    assert len(child) <= len(family)
                    family = child
                actual = {trajectory(a + j, n) for j in range(d)}
                assert family == actual, (n, d, a)
                merged += len(family) <= 1
                comparisons += 1
            k = min(n, max(0, d.bit_length() - 1))
            assert k * k * merged <= (n - k) * 2**n
            counts.append(merged)
        assert counts == sorted(counts, reverse=True)
        print(n, 2**n, *counts)
    print(f"Block comparisons: {comparisons}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_pairs()
    check_blocks()
