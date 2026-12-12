"""Check the two-summand deadline counts with exact integer arithmetic."""

from verify_additive import center, extract, first, packed, shortcut_hit


def pair_counts(limit):
    """Yield N, both deadlines, the double-hit count and the mixed count."""
    # A coefficient has at most limit+1 summands, including high degrees.
    width = ((limit + 1).bit_length() + 7) // 8
    max_bits = (limit + 1).bit_length()
    hits = [first(i, 8 * max_bits) for i in range(limit + 1)]
    for bits in range(2, max_bits + 1):
        lo = max(2, 2 ** (bits - 1) - 1)
        hi = min(limit, 2**bits - 2)
        u, v = center(bits), 723 * bits // 100
        assert u <= v
        a = packed([0] + [int(t <= u) for t in hits[1 : hi + 1]], width)
        b = packed([0] + [int(t > v) for t in hits[1 : hi + 1]], width)
        both = extract(a * a, width, hi + 1)
        mixed = extract(a * b, width, hi + 1)
        for n in range(lo, hi + 1):
            assert 0 <= both[n] <= n - 1 and 0 <= mixed[n] <= n - 1 - both[n]
            yield n, u, v, both[n], mixed[n]


def direct(n):
    """Count pairs using shortcut steps and a second threshold calculation."""
    bits = (n + 1).bit_length()
    u = max(k for k in range(8 * bits + 1) if 4**k <= 3**k << (3 * bits))
    v = (723 * bits) // 100
    a = [shortcut_hit(i, u) for i in range(n)]
    b = [shortcut_hit(i, v) for i in range(n)]
    return (
        n,
        u,
        v,
        sum(a[i] and a[n - i] for i in range(1, n)),
        sum(a[i] and not b[n - i] for i in range(1, n)),
    )


def main():
    for t, k in enumerate((121602048, 243204096, 486408192), 252):
        n = (1 << 34) + k
        bits = (n + 1).bit_length()
        u, v = center(bits), 723 * bits // 100
        assert (u, v) == (252, 253)
        assert shortcut_hit(n - k, u)
        assert first(k, v + 1) == t
        assert shortcut_hit(k, u) == (t <= u)
        assert shortcut_hit(k, v) == (t <= v)
        print("Boundary pair", n, "second start", k, "first hit", t)
    print("N  center  late  both early  early and a miss  positive pairs")
    limit = 1 << 18
    max_direct = 1024
    first_mixed = None
    minimum = None
    count = 0
    # Sums 0 and 1 have no decomposition into two positive starts.
    few = {d: 2 for d in (1, 2, 3, 4, 5, 10, 29, 30, 100)}
    for entry in pair_counts(limit):
        n, u, v, both, mixed = entry
        count += 1
        assert count == n - 1
        if n <= max_direct or n in (4096, 16383, 65536, 131072, limit - 1, limit):
            assert entry == direct(n)
        for d in few:
            few[d] += d * mixed < n + 1
        if n == 29:
            assert mixed == 1 and few[29] == 29 and few[30] == 28
        if first_mixed is None and mixed:
            first_mixed = n
        if minimum is None or both * minimum[1] < minimum[0] * (n - 1):
            minimum = (both, n - 1, n)
        if n in (2, 27, 28, 29, 30, 31, 32) or (n >= 64 and n & (n - 1) == 0):
            print(*entry, n - 1)
    assert count == limit - 1
    assert first_mixed == 28 and minimum[0] > 0
    print("All sums from 2 through", limit, "checked by convolution")
    print("Complete direct comparison through", max_direct, "plus six larger samples")
    print("First mixed pair at", first_mixed)
    print("N d number of sums k<N with d*mixed(k)<k+1")
    for d, q in few.items():
        print(limit + 1, d, q)
    print(
        "Minimum double-hit fraction",
        str(minimum[0]) + "/" + str(minimum[1]),
        "at",
        minimum[2],
    )


if __name__ == "__main__":
    main()
