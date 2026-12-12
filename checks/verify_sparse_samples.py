"""Small exact checks of the spectral identities and of the uniform fast-hit construction.

The spectral tests use integer coefficients in dyadic cyclotomic rings. The
location tests construct and follow actual orbits. Neither proves an asymptotic.
"""
from collections import Counter
from functools import lru_cache


def shortcut(n):
    return (3*n+1 if n % 2 else n) // 2


@lru_cache(None)
def forward(n, t):
    q = 0
    for _ in range(t):
        q += n % 2
        n = shortcut(n)
    return n, q


def norm_square(coeff, order):
    # For a primitive dyadic root z, z^(order/2) = -1. Keep the
    # power-basis coefficients of the product with its conjugate.
    half = order // 2
    values = Counter()
    for x, a in coeff.items():
        for y, b in coeff.items():
            diff = (x-y) % order
            values[diff % half] += (1 if diff < half else -1) * a * b
    return values


def check_period(n, numerator, denominator):
    """Check (2)–(4) of CollatzCountSpectra on every feasible frequency pair.

    The transform is unnormalized. All mode arguments use the common
    denominator 'order'. The lift restriction for (4) selects alternating
    initial counts, with both choices tested.
    """
    length = 1 << n
    order = length * denominator
    twist = length * numerator

    def transform(k, p, t, xi):
        values = Counter()
        for a in range(1 << k):
            endpoint, count = forward(a, k)
            if count == p:
                values[(t*endpoint - xi*a) % order] += 1
        return values

    cuts = groups = 0
    for p in range(n+1):
        for i in range(1, n+1):
            low_count = 1 << i
            high_count = 1 << (n-i)
            for z in range(high_count):
                base = (3**p * numerator + z * denominator) % order
                w = low_count*base % order
                # Check Parseval both for all q and for two complementary restrictions.
                left = [Counter() for _ in range(3)]
                right = [Counter() for _ in range(3)]
                for lift in range(low_count):
                    xi = (base + lift*(order // low_count)) % order
                    assert (length*xi - 3**p * twist) % order == 0
                    pieces = [Counter() for _ in range(3)]
                    for q in range(max(0, p-(n-i)), min(i, p)+1):
                        v = low_count*(3**(p-q)*numerator +
                                       denominator*(z*pow(3**q, -1, high_count) % high_count)) % order
                        assert (3**q*v - w) % order == 0
                        assert (high_count*v - 3**(p-q)*twist) % order == 0
                        first = transform(i, q, v, xi)
                        last = transform(n-i, p-q, twist, v)
                        parity = 1 + q % 2
                        for x, a in first.items():
                            for y, b in last.items():
                                pieces[0][(x+y) % order] += a*b
                                pieces[parity][(x+y) % order] += a*b
                        if lift == 0:
                            for power, coefficient in norm_square(last, order).items():
                                value = low_count * sum(first.values()) * coefficient
                                right[0][power] += value
                                right[parity][power] += value
                    assert pieces[0] == transform(n, p, twist, xi)
                    for u in range(3):
                        left[u].update(norm_square(pieces[u], order))
                    cuts += 1
                for lhs, rhs in zip(left, right):
                    assert all(lhs[k] == rhs[k] for k in set(lhs) | set(rhs))
                    groups += 1
    return cuts, groups


def witness(x, bits, power):
    """Exhibit a unit in (x, x + x/bits^power] at a 1.1-bit deadline."""
    assert 2**bits <= x < 2**(bits+1)
    size = bits**(power+1)
    for j in range(1, bits // 100):
        scaled = x * 3**j
        t = (scaled // size).bit_length() - 1
        assert size << t <= scaled < size << (t+1)
        assert t >= 7*j
        for offset in range(4, 10):
            seed = (scaled >> t) + offset
            if seed % 2 == 0 or seed % 3 == 0:
                continue
            assert (2 << t) < (seed << t) - scaled < (12 << t)
            # In each 4 consecutive exponents one can invert the odd
            # step and remain a unit. The spare time is all doublings.
            z, used = seed, 0
            for _ in range(j):
                r = next(i for i in range(4, 8) if (z << i) % 9 in (4, 7))
                z = ((z << r)-1) // 3
                used += r
            start = z << (t-used)
            assert forward(start, t) == (seed, j)
            assert 0 <= (seed << t) - 3**j * start < 1 << t
            assert start > x and (start-x)*bits**power <= x
            n = start
            for time in range(11*bits // 10 + 1):
                if n == 1:
                    return j, seed, time
                n = n // 2 if n % 2 == 0 else 3*n+1
    raise ValueError(f"no witness in the test set for {bits=} {power=}")


if __name__ == "__main__":
    totals = [0, 0]
    for n in range(1, 7):
        for a, b in ((0, 1), (1, 2), (1, 4), (3, 8)):
            cut, group = check_period(n, a, b)
            totals[0] += cut
            totals[1] += group
    print("exact convolution identities", totals[0], "restricted Parseval identities", totals[1])
    print("bits B shift j seed ordinary_time")
    for L in (2048, 4096):
        for B in (1, 2, 3):
            for shift in (0, 1, 2):
                anchor = 2**L + (2**L * shift) // 3
                print(L, B, shift, *witness(anchor, L, B))
