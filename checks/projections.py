"""Small exact tests of the mixed moment argument. No sampled Fourier phases."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from check import check, word_data


def split(word):
    s = sum(word)
    weights = [2**a * 3**(s-sum(word[:a])) for a in range(len(word)+1)]
    a = weights.index(max(weights))
    b = sum(word[:a])
    return s, a, b


def gap_series(suffix):
    # Reverse the bits and use the inverse of two modulo the ternary scale.
    mod = 3**sum(suffix)
    odd = 0
    total = 0
    for i, bit in enumerate(reversed(suffix), 1):
        if bit:
            total += 3**odd * pow(2, -i, mod)
            odd += 1
    return total % mod


def fragments(t):
    # Independent, nonidentically distributed parity bits of probabilities
    # 2/5 and 3/5. Keep raw numerators with common denominator 5**t.
    rows = defaultdict(Counter)
    for w in product((0, 1), repeat=t):
        _, B, _, x = word_data(w)
        s, a, b = shape = split(w)
        q = s-b
        L = (1 << a)*3**q
        U, V = w[:a], w[a:]
        BU, BV = word_data(U)[1], word_data(V)[1]
        check(3*B <= s*L and L >= 1 << t, ("enclosure", w))
        check(B == 3**q * BU + (BV << a), ("split", w))
        check(BV % (3**q) == (gap_series(V) << len(V)) % (3**q), ("gaps", w))
        mass = 1
        for i, bit in enumerate(w):
            mass *= 3 if bit == i % 2 else 2
            if w[i:i+2] == (1, 0):
                switched = w[:i] + (0, 1) + w[i+2:]
                y = word_data(switched)[3]
                check((3**(1+sum(w[:i]))*(x-y) - (1 << i)) % (1 << t) == 0,
                      ("swap", w, i))
        rows[shape][B, BU % (1 << a), BV % (3**q)] += mass
    return rows


def convolute(left, right, binary, ternary):
    out = Counter()
    for (B, x, y), v in left.items():
        for (C, z, w), u in right.items():
            out[B+C, (x+z) % binary, (y+w) % ternary] += u*v
    return out


def energy(counter, scale):
    return Fraction(sum(v*v for v in counter.values()), scale)


def check_moments(t):
    rows = fragments(t)
    # The moment bounds have rational coefficients at every even order.
    alpha = Fraction(1, 5)
    nu2 = 1-3*Fraction(4, 25)*Fraction(21, 25)
    check(sum(sum(row.values()) for row in rows.values()) == 5**t, "total mass")
    for (s, a, b), row in rows.items():
        q = s-b
        binary, ternary = 2**a, 3**q
        dist = Counter({(0, 0, 0): 1})
        for m in (2, 4, 6):
            dist = convolute(dist, row, binary, ternary)
            offsets, projections = Counter(), Counter()
            for (B, left, right), mass in dist.items():
                offsets[B] += mass
                projections[left, right] += mass
            check(len(offsets) == len(dist), ("inconsistent projections", t, s, a, b, m))
            raw, relaxed = [energy(d, 5**(t*m)) for d in (offsets, projections)]
            bound = ((1+alpha**m)**a * (1+2*nu2**(m//2))**q)/(binary*ternary)
            check(raw <= relaxed <= bound, ("moment estimate", t, s, a, b, m))
    return len(rows)


if __name__ == "__main__":
    n = sum(check_moments(t) for t in range(1, 11))
    print(f"Verified swaps, gap sums and moments 2, 4 and 6 for {n} shapes through length 10.")
