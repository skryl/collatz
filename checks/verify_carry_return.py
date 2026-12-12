"""Exact finite tests for the two uses of Collatz.Carry.first_small."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations


def cuts():
    def compare(a, b):
        return pow(a, a) - pow(3, b) * pow(b, b) * pow(a - b, a - b)

    assert compare(111532, 67933) < 0 < compare(151357, 92190)
    assert Fraction(16417941206, 10**10) < Fraction(111532, 67933)
    assert Fraction(151357, 92190) < Fraction(16417941209, 10**10)
    print("entropy root lies between 111532/67933 and 151357/92190")


def offsets():
    # The regular words have length 8, sum 18 and last letter 1.
    q = 3**8
    counts = Counter()
    for w in combinations(range(1, 17), 6):
        r = sum(3**i * pow(2, -t, q) for i, t in enumerate(w + (17, 18))) % q
        counts[r] += 1
    assert sum(counts.values()) == 8008 > q
    return counts


def check_blend():
    counts = offsets()
    q = 3**8
    one = Fraction(1, q)
    for prior in ({0: 1}, {0: 1, 15: 2, 6559: 3}, {i: 1 for i in range(q)}):
        p = {d: Fraction(v, sum(prior.values())) for d, v in prior.items()}
        dev = sum(abs(p.get(x, 0) - one) for x in range(q))
        rate = 1 / (1 + q * dev)
        if dev:
            public = [
                rate * sum(v * counts[(d - x) % q] for x, v in p.items()) / 8008
                for d in range(q)
            ]
        else:
            # Every fixed translation of the uniform law is uniform.
            assert set(p.values()) == {one}
            public = [one] * q
        rest = [one - x for x in public]
        assert min(rest) >= 0 and sum(rest) == 1 - rate
        assert 1 - rate <= q * dev
        assert all(x + (y / 128) * 128 == one for x, y in zip(public, rest))
        assert rate * q / 8008 + (1 - rate) * 100 / 128 < 1
        print(
            "blend support",
            len(p),
            "regular probability",
            rate,
            "nonzero reserve digits",
            sum(bool(x) for x in rest),
        )


def apply(x, word):
    for e in word:
        x, rem = divmod((x << e) - 1, 3)
        assert not rem and x % 3 and x % 2
    return x


@lru_cache(None)
def best(n, x):
    if not n:
        return ()
    candidates = []
    for e in range(1, 4 * n + 1):
        if (x << e) % 9 in (4, 7):
            y = ((x << e) - 1) // 3
            candidates.append((e,) + best(n - 1, y % 3**n))
    return min(candidates, key=sum)


def pair(n, z):
    base = 3 * z + 2
    w = best(n, 3 * (z % 3**n) + 2)
    end = apply(base, w)
    e = next(j for j in range(1, 7) if (end << j) % 9 == 7)
    return (w + (e,), w + (e + 6,))


def check_pairs():
    tested = 0
    for n in range(7):
        q = 3 ** (n + 1)
        for z in range(q):
            words = pair(n, z)
            assert words[0] != words[1]
            assert all(
                len(w) == n + 1 and sum(w) <= sum(best(n, 3 * (z % 3**n) + 2)) + 12
                for w in words
            )
            for w in words:
                y = apply(3 * z + 2, w)
                assert y % 3 == 2
                for extra in (1, 2, 2**80 + 13):
                    v = z + extra * q
                    assert pair(n, v) == words
                    y1 = apply(3 * v + 2, w)
                    assert y1 - y == (3 * extra << sum(w))
                    tested += 1
        # One odd representative of every admissible class in the audit.
        roots = [x for x in range(1, 2 * q, 2) if x % 3]
        assert len(set(x % q for x in roots)) == len(roots) == 2 * 3**n
        assert max(sum(best(n, x % q)) for x in roots) == (0, 4, 7, 10, 12, 14, 17)[n]
    print("return lifts checked", tested)


def check_history():
    n, r = 4, 12
    radix = 3 ** (n + 1)
    start = 2**160 + 17
    paths = [(start, 0)]
    for _ in range(r):
        paths = [
            ((apply(3 * z + 2, w) - 2) // 3, total + sum(w))
            for z, total in paths
            for w in pair(n, z)
        ]
    modulus = radix ** ((4 * n + 14) * r)
    records = set()
    for z, total in paths:
        noise = radix**r * z - (start << total)
        assert 2 * abs(noise) < modulus
        records.add((total, noise % modulus))
    assert len(records) == 2**r
    print(
        "return histories",
        len(records),
        "public totals",
        len(set(t for t, _ in records)),
    )


if __name__ == "__main__":
    cuts()
    check_blend()
    check_pairs()
    check_history()
