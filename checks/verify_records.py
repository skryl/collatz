"""Check exact landing records and variations, with no infinite-trajectory inference."""

from collections import Counter
from fractions import Fraction


def shortcut(n, bound):
    """Track the integer numerator of the affine intercept at every step."""
    y, q, z, slope = n, 0, 0, 1
    for t in range(1025):
        assert (y << t) == slope * n + z
        if y <= bound:
            assert slope == 3**q
            assert ((y << t) - z) // slope == n
            if t:
                assert 2 * y > bound
            return y, t, q
        if y % 2:
            z = 3 * z + (1 << t)
            q += 1
            slope *= 3
            y = (3 * y + 1) // 2
        else:
            y //= 2
    raise AssertionError(("shortcut cap", n, bound))


def ordinary(n, bound):
    y, q = n, 0
    for steps in range(2049):
        if y <= bound:
            return y, steps - q, q
        if y % 2:
            q += 1
            y = 3 * y + 1
        else:
            y //= 2
    raise AssertionError(("ordinary cap", n, bound))


def variations(records, x, h):
    """All shifts -h to h. Update the difference of the histograms one site at a time."""
    out = []
    for m in range(x, 2 * x):
        a = Counter(records[m : m + h])
        b = Counter(records[m - h : m])
        loss = sum((a - b).values())
        for d in range(-h, h + 1):
            assert 0 <= loss <= abs(d)
            if m < x + 16 or m % 89 == 0:
                other = Counter(records[m + d : m + d + h])
                assert b == other
                assert 2 * loss == sum(
                    abs(a[k] - other[k]) for k in a.keys() | other.keys()
                )
            out.append(loss)
            left = records[m + d]
            right = records[m + d + h]
            loss += b[left] <= a[left]
            b[left] -= 1
            loss -= b[right] < a[right]
            b[right] += 1
    return out


def main():
    x = 2048
    widths = (1, 7, 16)
    previous = {}
    print("X H R mean_max_TV mean_max_deficit")
    for bound in (1, 4, 32, 128, 512, 2048, 8192):
        records = [None] + [
            shortcut(n, bound) for n in range(1, 2 * x + 2 * max(widths))
        ]
        for n, row in enumerate(records[1:], 1):
            assert row == ordinary(n, bound)
        for h in widths:
            v = variations(records, x, h)
            if h in previous:
                # Continuing every record to a smaller bound is a deterministic map.
                assert all(a <= b for a, b in zip(previous[h], v))
            previous[h] = v
            width = 2 * h + 1
            assert len(v) == width * x
            tv = sum(max(v[i : i + width]) for i in range(0, len(v), width))
            deficit = sum(
                max(abs(j - h) - d for j, d in enumerate(v[i : i + width]))
                for i in range(0, len(v), width)
            )
            if bound >= 2 * x + 2 * h:
                assert (tv, deficit) == (x * h, 0)
            print(x, h, bound, Fraction(tv, x * h), Fraction(deficit, x * h))


if __name__ == "__main__":
    main()
