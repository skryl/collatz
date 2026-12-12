#!/usr/bin/env python3
"""Independent integer checks of the ordinary deadline and its window count."""

from math import isqrt


def ordinary(n):
    return 3 * n + 1 if n % 2 else n // 2


def shortcut(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def first_hits(n, cap):
    hits = {}
    for t in range(cap + 1):
        if n in hits:
            break
        hits[n] = t
        n = ordinary(n)
    return hits


def prefix_check(stop):
    tests = descents = 0
    assert 2**19 <= 3**12
    for n in range(1, stop + 1):
        u = v = n
        odds = elapsed = 0
        bits = n.bit_length()
        for i in range(1, 128 * bits + 1):
            odds += u % 2
            u = shortcut(u)
            while elapsed < i + odds:
                v = ordinary(v)
                elapsed += 1
            tests += 1
            assert u == v
            if u <= n:
                descents += 1
                assert 19 * odds <= 12 * i
                assert 19 * elapsed <= 3968 * bits < 19 * 209 * bits
            if u == 1:
                break
    print(f"Through {stop} starts: {tests} clock equalities, {descents} descent bounds")

def scan(times, k, width, end):
    direct = sum(min(times[n:n + width]) > k for n in range(1, end + 1))
    hits = [0] + [n for n in range(1, end + width) if times[n] <= k] + [end + width]
    assert direct == sum(max(b - a - width, 0) for a, b in zip(hits, hits[1:]))
    return direct


def windows():
    # The last candidate is end + width - 1. Time zero is a hit at the target.
    cap = 209 * 17
    times = [first_hits(n, cap).get(1, cap + 1) for n in range(2**16 + 16)]
    assert times[0] == cap + 1 and times[1] == 0
    assert scan(times, 20, 4, 64) == 1
    assert scan(times, 209 * 7, 4, 64) == 0
    tests = 0
    for end in range(1, 257):
        for width in (1, 2, 3, 8, 17, 1 << isqrt(end.bit_length() - 1)):
            for k in (0, 1, 2, 5, 10, 20, 40, 100, 209 * end.bit_length()):
                scan(times, k, width, end)
                tests += 1
    print(f"{tests} window counts agree with the sorted gap formula")
    print("X width misses_at_8_steps_per_bit misses_at_209_steps_per_bit")
    for r in (0, 1, 2, 4, 6, 8, 10, 12, 14, 16):
        end, width = 2**r, 2**isqrt(r)
        print(end, width, *(scan(times, a * (r + 1), width, end) for a in (8, 209)))


if __name__ == "__main__":
    prefix_check(65536)
    windows()
