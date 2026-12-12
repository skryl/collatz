"""Finite meeting, repetition and two-map diagnostics on the same ordered pairs."""

from collections import Counter, defaultdict

from verify_phases import dot, ordinary, step


def prefix(f, n, k):
    values = [n]
    for _ in range(k):
        values.append(f(values[-1]))
    return values


def sample(r):
    N = 2**r - 1
    K, L, M = 5 * r, 8 * r, 20 * r
    hits = defaultdict(int)
    t_counts, c_counts, plus = Counter(), Counter(), Counter()
    paths = []
    for i, n in enumerate(range(1, N + 1)):
        t = prefix(step, n, K + 1)
        c = prefix(ordinary, n, M)
        elapsed = 0
        for y in t:
            assert c[elapsed] == y
            elapsed += 1 + y % 2
        path = frozenset(c)
        for y in path:
            hits[y] |= 1 << i
        t_counts[t[K]] += 1
        c_counts[c[L]] += 1
        plus[t[K + 1]] += 1
        paths.append((path, len(set(t[: K + 1])) < K + 1, t[K], t[K + 1]))

    intersections = flight = cycles = overlap = 0
    for i, (path, repeated, z, _) in enumerate(paths):
        partners = 0
        for y in path:
            partners |= hits[y]
        assert partners >> i & 1
        if r <= 8:
            assert partners == sum(
                1 << j for j, (q, *_) in enumerate(paths) if not path.isdisjoint(q)
            )
            assert all(
                (partners >> j & 1) or (z != a and z != b)
                for j, (_, _, a, b) in enumerate(paths)
            )
        intersections += partners.bit_count()
        matched = t_counts[z] + plus[z]
        assert matched <= partners.bit_count()
        if not repeated:
            flight += partners.bit_count()
            overlap += matched
        else:
            cycles += partners.bit_count() - matched

    T = dot(t_counts, t_counts)
    C = dot(c_counts, c_counts)
    mixed = dot(t_counts, c_counts)
    adjacent = T + dot(t_counts, plus)
    assert adjacent <= intersections <= N**2
    assert 0 <= flight <= intersections
    assert cycles + flight - overlap == intersections - adjacent
    assert mixed**2 <= T * C
    print(
        N,
        T,
        C,
        mixed,
        intersections,
        flight,
        cycles,
        overlap,
        intersections - 2 * T,
        2 * T - 3 * C,
        intersections - adjacent,
    )


if __name__ == "__main__":
    print(
        "N same_T same_C mixed intersect no_repeat repeated_unmatched no_repeat_matched gap contrast intersect_minus_adjacent"
    )
    assert (3 * 8192 + 1) ** 147 < 2**233 * 8192**147
    assert 2**84 < 3**53
    d, e = min(
        (d, e)
        for d in range(1, 318)
        for e in range(d, 2 * d)
        if 380 * d < 233 * e and 84 * e < 137 * d
    )
    assert (d, e) == (317, 517)
    for r in (4, 6, 8, 10, 12, 14):
        sample(r)
