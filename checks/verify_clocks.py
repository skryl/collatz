"""Integer cross-checks for the finite deadlines. No statistical inference."""

from math import isqrt
from verify_coverage import gap_count, odd_cost
from verify_deadlines import ordinary, shortcut


def times(n):
    """Return the first ordinary, shortcut and odd clocks at one."""
    t, p, y = 0, 0, n
    while y != 1 and t < 2048:
        p += y % 2
        y = shortcut(y)
        t += 1
    assert y == 1 and p == odd_cost(n)
    x = n
    for _ in range(t + p):
        assert x != 1
        x = ordinary(x)
    assert x == 1
    return t + p, t, p


def misses(values, budget, end, width):
    hits = [i for i in range(1, end + width) if values[i] <= budget]
    result = gap_count(end, width, hits)
    # Independent sliding count. At the last anchor the window ends at end + width - 1.
    left = total = live = 0
    for i in range(1, end + width):
        live += values[i] <= budget
        if i >= width:
            total += not live
            left += 1
            live -= values[left] <= budget
    assert left == end and total == result
    return result


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    assert 3**200 < 2**317
    assert 3 * 200 * 100 < 723 * (2*200 - 317)
    assert 2 * 200 * 100 < 482 * (2*200 - 317)
    assert 200 * 100 < 241 * (2*200 - 317)
    print("All three rational upper bounds checked by integer powers.")
    print("L X D C723 T482 Odd241 Odd3L")
    rows = [[0], [0], [0]]
    for L in range(19):
        end, width = 2**L, 2**isqrt(L)
        for n in range(len(rows[0]), end + width):
            for row, clock in zip(rows, times(n)):
                row.append(clock)
        results = [misses(row, p * (L+1) // 100, end, width)
                   for row, p in zip(rows, (723, 482, 241))]
        last = misses(rows[2], 3 * L, end, width)
        print(L, end, width, *results, last)
    assert last == 395
    print(f"Three clocks checked through {len(rows[0]) - 1} starts.")


if __name__ == "__main__":
    main()
