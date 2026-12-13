"""Exact arithmetic checks for Spread, Phases, Relative and Rees.

No floating point, and no use of the asymptotic inequalities as test inputs.
"""
from collections import defaultdict
from itertools import product
from random import Random

from check import check, step, word_data


def centered(x, m):
    x %= m
    return x if 2*x <= m else x-m


def raw(word, d):
    """Compute W and the raw dyadic sum directly from shifted inverse digits."""
    n = len(word)
    w = digits = 0
    q = 1
    for j, bit in enumerate(word):
        if bit:
            q *= 3
            length = n-j
            w = 3*w + pow(2, -length, q)
            digits += (-pow(q, -1, 1 << (length+d)) >> length) % (1 << d)
    return w, -q * digits % (1 << d)


def words(limit):
    visits = fragments = 0
    for n in range(1, limit + 1):
        for w in product((0, 1), repeat=n):
            scale, offset, _, x = word_data(w)
            y = x
            for bit in w:
                check(y % 2 == bit, ("parity", w))
                y = step(y)
            for d in (1, 2, 5, 11):
                W, digits = raw(w, d)
                check(W % scale == y < scale, ("reduction", w))
                check(W % (1 << d) == digits, ("digits", w, d))
                check(y == offset*pow(2, -n, scale) % scale, ("offset", w))
                visits += 1
            if w[0] == 1:
                # Replay the actual odd-to-odd clock of the least exact input.
                z = x if y % 2 else x+(1 << n)
                positions = [i for i, bit in enumerate(w) if bit]+[n]
                for i, j in zip(positions, positions[1:]):
                    check(z % 2 == 1, ("odd", w, i))
                    z, remainder = divmod(3*z+1, 1 << (j-i))
                    check(remainder == 0 and z % 2 == 1, ("gap end", w, j))
                check(z == (y if y % 2 else y+scale), ("lift", w))
            for j in range(n):
                for end in range(j+1, n+1):
                    local = w[j:end]
                    t = end-j
                    h = sum(w[:end])
                    q = 3**h
                    m = n-j
                    b = word_data(local)[1]
                    value = 0
                    i = sum(w[:j])
                    for k in range(j, end):
                        if w[k]:
                            i += 1
                            value += 3**(h-i)*pow(2, k-n, 3**i)
                    check(0 <= value < t*q, ("raw range", w, j, end))
                    check(value % q == b*pow(2, -m, q) % q, ("fragment", w, j, end))
                    fragments += 1
    return visits, fragments


def raw_tests():
    cases = small = large = 0
    for i in range(1, 16):
        q = 3**i
        for delay in range(8, 42):
            for d in range(1, 9):
                R = 1 << d
                v = pow(2, -delay, q)
                contributions = [(v << k) % q for k in range(6)]
                for h in range(1, R):
                    b = centered(q*h, R)
                    if 16*abs(b) <= R:
                        # Reduced-carry test in reverse and via reciprocity forward.
                        ref = b*pow(2, -delay-d, q)
                        m = 1 << (delay+d)
                        fwd = b*pow(q, -1, m)
                        small += 1
                    else:
                        ref = v
                        m = 1 << delay
                        fwd = pow(q, -1, m)
                        large += 1
                    rev_good = 8*abs(centered(ref, q)) > q
                    fwd_good = 8*abs(centered(fwd, m)) > m
                    if rev_good or fwd_good:
                        changes = [abs(centered(h*(y-x), R))
                                   for x, y in zip(contributions, contributions[1:])]
                        check(48*max(changes) >= R, ("carry", i, delay, d, h))
                        cases += 1
    return cases, small, large


def swap_tests():
    # All boundary words with a hidden legal swap, including unsafe entrances.
    cases = 0
    for size in range(9):
        for w in product((0, 1), repeat=size):
            for j in range(size+1):
                left, right = w[:j], w[j:]
                a = word_data(left+(1, 1, 0, 1)+right)
                b = word_data(left+(1, 1, 1, 0)+right)
                check(a[0] == b[0] and a[2] == b[2], ("swap safety", w, j))
                phase = (1 << (j+2))*pow(3, -sum(left)-3, 1 << (size+4))
                check((a[3]-b[3]+phase) % (1 << (size+4)) == 0, ("swap phase", w, j))
                cases += 1
    return cases


def seed_tests():
    rng = Random(49261)
    cases = 0
    for B, a in ((2, 3), (3, 2)):
        for _ in range(5000):
            # Start with a known centered representative. Force a crossing.
            D = 160
            v = rng.randrange(1, 20)
            u = a*rng.randrange(-2000, 2000)+1
            r = u*a**v
            check(8*abs(r) <= B**D, ("black", B, u, v))
            L = P = 0
            while P <= v:
                bit = rng.getrandbits(1)
                L += 1 if B == 2 else bit
                P += 1 if B == 3 else bit
            q = 12
            seed = -u*pow(B, L-D, a**q) % (a**q)
            extra = power = 0
            for _ in range(q):
                n = B**(D-L-extra)
                m = a**(1+power)
                proxy = seed*pow(B, extra, m) % m
                residue = r*pow(a, -P-power, n) % n
                check((residue*m-u-n*proxy) % (n*m) == 0, ("seed", B, u, v))
                bit = rng.getrandbits(1)
                extra += 1 if B == 2 else bit
                power += 1 if B == 3 else bit
                cases += 1
    return cases


def residue_tests():
    cases = 0
    for s in range(1, 7):
        Q = 3**s
        for d in range(8):
            R = 2**d
            fibers = defaultdict(set)
            for u in range(Q):
                fibers[u % R].add(u * pow(R, -1, Q) % Q)
            for z in range(R):
                left = z * pow(R, -1, Q) % Q
                num = len(range(z, Q, R))
                check(fibers[z] == {(left+j) % Q for j in range(num)}, ("arc", s, d, z))
                cases += 1
    return cases


def transitions():
    runs = powers = 0
    for B, a in ((2, 3), (3, 2)):
        for D in range(2, 12):
            old = B**D
            for u, v in ((1, 1), (int(B == 2), int(B == 3))):
                new = B**(D-u)
                factor = a**v
                inv = pow(factor, -1, new)
                for r in range(-(old//8), old//8+1):
                    y = centered(r*inv, new)
                    if 8*abs(y) <= new:
                        check(factor*y == r, ("consecutive", B, D, r, y))
                        runs += 1
                        powers += v
    return runs, powers


def continuations():
    cases = 0
    for n in range(1, 9):
        for w in product((0, 1), repeat=n):
            Q, b, _, _ = word_data(w)
            for t in range(6):
                period = 1 << (n+t)
                inv = pow(Q, -1, period)
                for v in product((0, 1), repeat=t):
                    tail = word_data(v)[3]
                    expected = ((tail << n)-b)*inv % period
                    actual = word_data(w+v)[3]
                    check(actual == expected, ("continuation", w, v))
                    cases += 1
    return cases


if __name__ == "__main__":
    print("Word precisions and fragment cuts:", words(11))
    print("Good raw tests, small and large branch visits:", raw_tests())
    print("Safe swaps:", swap_tests())
    print("Crossing phase identities:", seed_tests())
    print("Residue arcs:", residue_tests())
    print("Consecutive small phases and valuation increments:", transitions())
    print("Prefix and continuation pairs:", continuations())
