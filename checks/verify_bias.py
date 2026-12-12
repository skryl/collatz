"""Check parity certificates and the arithmetic word count independently."""

from collections import Counter
from math import comb


def step(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def run(n, t):
    q = w = 0
    for _ in range(t):
        q += n % 2
        w = 2 * w + n % 2
        n = step(n)
    return n, q, w


def decode(w, t):
    # Process bits from low to high, using the rightmost letters first.
    p = u = 0
    for i in reversed(range(t)):
        if w % 2:
            u += 3**p << i
            p += 1
        w >>= 1
    x = -u * pow(3**p, -1, 1 << t) % (1 << t)
    return x, p, u


def full_period(t):
    seen = bytearray(1 << t)
    histogram = Counter()
    for w in range(1 << t):
        x, p, u = decode(w, t)
        assert not seen[x]
        seen[x] = 1
        y, q, v = run(x, t)
        assert (v, q, y << t) == (w, p, 3**p * x + u)
        histogram[p] += 1
    assert all(seen)
    assert all(histogram[p] == comb(t, p) for p in range(t + 1))


def check_constants():
    assert 97**5 < 32**5 * 2**8
    for n in range(1, 32):
        assert run(n, 70)[0] in (1, 2)
    for n in range(32, 65536):
        assert (2 * step(n)) ** 5 <= n**5 << (8 * (n % 2))


def check_horizons(k):
    t = 9 * k
    total = (1 << k) - 1
    reject = late = reject_hit = 0
    for n in range(1, total + 1):
        y, q, w = run(n, t)
        if k <= 10 or n % 271 == 1:
            a, p, u = decode(w, t)
            assert (a, p, 3**p * n + u) == (n, q, y << t)
        # A final 2 could be the first visit to 2.
        hit = y == 1 or (y == 2 and run(n, t - 1)[0] == 1)
        reject += q > 5 * k
        late += not hit
        reject_hit += q > 5 * k and hit
        if q <= 5 * k and not hit:
            assert any(run(y, i)[0] == 1 for i in range(1, 71))
        if n % 4093 == 1 or k <= 9:
            x = n
            ones = 0
            reached = False
            for j in range(t + 1):
                reached |= x == 1
                if not reached and 8 * ones + 5 * k <= 5 * j:
                    z = x
                    for _ in range(70):
                        z = step(z)
                        if z == 1:
                            break
                    assert z == 1
                ones += x & 1
                x = step(x)
    return total, reject, late, reject_hit


def main():
    check_constants()
    for t in range(19):
        full_period(t)
    print("complete parity words checked", 2**19 - 1)
    print("k starts rejected no_hit_by_9k rejected_after_hit")
    for k in (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 16, 18):
        print(k, *check_horizons(k))
    # Modify only the transition at 5. Its parity word then matches that of 1.
    x = 5
    for j in range(1000):
        assert x % 2 == (1 - j % 2) and x != 1
        x = 10 if x == 5 else step(x)
    print("modified 5,10 cycle agrees with the 1,2 parity prefix for 1000 steps")


if __name__ == "__main__":
    main()
