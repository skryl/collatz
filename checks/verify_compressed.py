"""Cross-check the compressed depth and both ways a maximum can be retained."""

from fractions import Fraction
from math import isqrt

from verify_trace import apply_shortcut, least_ratio, odd_step, valid


def shortcut(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def forward(k, length):
    left, right = 2**k, 2 ** (k + 1)
    long, short, images = set(), set(), set()
    for u in range(1, 2 * right + 1):
        peak = 0
        x = u
        for j in range(length + 1):
            peak = max(peak, x)
            if j == length:
                images.add(x)
            if left <= x < right and peak <= 2 * x:
                if j == length:
                    long.add(x)
                elif u * u <= x and j >= 3 * k // 2:
                    short.add(x)
            x = shortcut(x)
    assert len(long | short) <= len(images) + length * isqrt(right)
    return long, short


def backward(m, length):
    # Invert the shortcut without using the odd-to-odd recurrence.
    k = m.bit_length() - 1
    source = {m}
    short = False
    for j in range(length):
        if j >= 3 * k // 2 and any(x * x <= m for x in source):
            short = True
        source = {v for y in source for v in (2 * y, (2 * y - 1) // 3)
                  if 0 < v <= 2 * m and shortcut(v) == y}
        if not source:
            break
    return bool(source), short


def verify_filter(k):
    left, right = 2**k, 2 ** (k + 1)
    old = set()
    for u in range(1, 2 * right):
        x = apply_shortcut(u, k)
        if left <= x < right and u <= 2 * x:
            old.add(x)
    counts = []
    for length in (0, k, 3 * k // 2, 18 * (k + 2)):
        long, short = forward(k, length)
        for m in range(left, right):
            assert backward(m, length) == (m in long, m in short)
        if length >= k:
            assert long | short <= old
        if length == 0:
            assert long == set(range(left, right))
        counts.append(len(long | short))
    return len(old), counts


def ratio_at(m, times):
    states = [x for x in range(1, m + 1) if valid(x)]
    edges = [(x, odd_step(x)) for x in states if odd_step(x) <= m]
    floor = {x: Fraction(1, x) for x in states}
    q, result = floor, {}
    for j in range(max(times) + 1):
        if j in times:
            result[j] = q[m]
        r = floor.copy()
        for x, y in edges:
            r[y] = max(r[y], (3 * x * q[x] + Fraction(3, 16)) / (3 * x + 1))
        if q == r:
            result.update({t: q[m] for t in times if t > j})
            break
        q = r
    return result


def verify_depth(m):
    images = set(range(1, m + 1))
    best = m
    times = {m}
    for j in range(18 * (m.bit_length() + 1) + 1):
        depth = min(m, j + len(images))
        best = min(best, depth)
        times.update({depth, 2 * depth})
        images = {shortcut(x) for x in images}
    assert set(ratio_at(m, times).values()) == {least_ratio(m)}
    return best


def main():
    print("k  old  retained at lengths 0, k, floor(3k/2), 18(k+2)")
    for k in range(11):
        old, counts = verify_filter(k)
        print(f"{k:2} {old:4}", *counts)
    checked = [m for m in range(7, 257) if valid(m)]
    assert all(0 < verify_depth(m) <= m for m in checked)
    print(f"Exact rational checks passed for all {len(checked)} units in [7,256].")
    for m in [511, 1021, 3077]:
        best = verify_depth(m)
        print(f"M={m}, smallest measured depth {best}, same optimum at both depths.")
    assert all(backward(1, length)[0] for length in (1, 10, 100))
    # A short source can contribute even if no long path remains.
    k = (3077).bit_length() - 1
    assert backward(3077, 18 * (k + 2)) == (False, True)
    print("The short-source exception retains 3077 after the long test drops it.")


if __name__ == "__main__":
    main()
