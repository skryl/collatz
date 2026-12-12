"""Independent integer examples of the short-block parity tests."""

from decimal import Decimal, localcontext
from math import isqrt

from verify_bias import run, step


def center(k):
    s = max(j for j in range(5 * k + 1) if 4**j <= 4**k * 3**j)
    assert 4 ** (s + 1) > 4**k * 3 ** (s + 1)
    return s


def integer_checks():
    with localcontext() as context:
        context.prec = 70
        rate = 1 / (1 - Decimal(3).ln() / (2 * Decimal(2).ln()))
        for k in range(1, 257):
            assert center(k) == int(rate * k)


def sample(k):
    N = 2**k - 1
    s = center(k)
    t = (isqrt(k) + 1) * k.bit_length()
    tests = {t, 2 * t, 4 * t}
    data = {l: [0, 0, 0, 0] for l in tests}
    for n in range(1, N + 1):
        x = run(n, s)[0]
        ones = pairs = 0
        for j in range(1, 4 * t + 1):
            y = step(x)
            assert (x % 4 == 3) == (x % 2 == y % 2 == 1)
            ones += x % 2
            pairs += x % 4 == 3
            x = y
            assert 2 * ones - j <= pairs + 1
            if j in tests:
                d = data[j]
                d[0] += 2 * ones - j
                d[1] += pairs
                d[2] += 8 * (2 * ones - j) > j
                d[3] += 8 * pairs > j
                if n % 1009 == 1 or k <= 10:
                    _, p, w = run(n, s + j + 1)
                    v = w % (2 ** (j + 1))
                    assert (v & (v >> 1)).bit_count() == pairs
                    assert (v >> 1).bit_count() == ones <= p
    for j in sorted(tests):
        print(k, s, j, N * j, *data[j])


if __name__ == "__main__":
    integer_checks()
    print("integer observation times checked for bit lengths 1 to 256")
    print("bits start length observations signed_sum pairs signed_flags pair_flags")
    for k in (1, 5, 8, 10, 12, 14, 16):
        sample(k)
