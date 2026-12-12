"""Integer and rational checks for the inverse entropy argument.

Run python3 checks/verify_carries.py with Python 3.9+.
The two-block example tests the edit and posterior sampling identities.
It does not test the asymptotic theorem or use its entropy hypothesis.
"""
from collections import defaultdict
from fractions import Fraction as F


def check(ok):
    if not ok:
        raise ArithmeticError("carry check failed")


def logs(x):
    """Enclose log(x) using the atanh expansion and a geometric tail."""
    x = F(x)
    t = (x-1)/(x+1)
    check(0 <= t <= F(1, 2))
    lo = 2 * sum(t**j/j for j in range(1, 121, 2))
    return lo, lo + 2*t**121/(121*(1-t*t))


def show_interval(name, lo, hi, digits=16):
    scale = 10**digits
    k = int(lo * scale)
    check(k < lo * scale <= hi * scale < k + 1)
    def decimal(m):
        return f"{m//scale}.{m%scale:0{digits}d}"
    print(f"{decimal(k)} < {name} < {decimal(k+1)}")


def constants():
    lo = F(164179412077248036943, 10**20)
    hi = lo + F(1, 10**20)
    l, L = logs(2)
    r, R = logs(3)
    check(lo*logs(lo)[1]+(lo-1)*logs(1/(lo-1))[1] < r)
    check(hi*logs(hi)[0]+(hi-1)*logs(1/(hi-1))[0] > R)
    a, b = r/L, R/l
    check(1 < a <= b < lo)
    show_interval("optimal cost", lo, hi)
    show_interval("inverse odd frequency", 1/hi, 1/lo)
    show_interval("width multiplier", 1/(hi-a), 1/(lo-b))
    show_interval("early span coefficient", (1-b/2)/(hi-a), (1-a/2)/(lo-b))
    g, G = lo*l-R, hi*L-r
    show_interval("shortcut coefficient", lo/G, hi/g)
    show_interval("ordinary coefficient", (lo+1)/G, (hi+1)/g)
    check(10**7 > 2*9**7 and 10**6 < 2*9**6)
    check(2**27 > 9)
    print("Reserve action has the required entropy for N >= 7.")


def correction(t):
    return F(1 - 4**t, 3 * 4**t)


def residue(x, modulus):
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


EDIT = {residue(correction(t), 9): t for t in range(9)}


def all_edits():
    check(len(EDIT) == 9)
    for n in range(1, 6):
        mod = 9**n
        offsets = [0]
        for j in range(n):
            terms = [residue(9**j*correction(t)/2**(27*j), mod) for t in range(9)]
            offsets = [(x+y) % mod for x in offsets for y in terms]
        check(len(offsets) == len(set(offsets)) == mod)
        print(f"{n} editable positions give all {mod} residues.")


def cap_six():
    check(13*pow(13, -1, 9) % 9 == 1)
    check([e for e in range(1, 6) if (2**e * pow(13, -1, 9)) % 9 in (4, 7)] == [4])
    check((2**4 * F(1, 13) - 1)/3 == F(1, 13))
    for length in range(1, 8):
        q = 3**length
        count = 0
        for y in range(q):
            d = 0 if y % 3 else 2
            start = y if d == 0 else 4*y + 1
            check(start % 3 != 0)
            # Keep an integer numerator with denominator 2^s.
            states = [(start, d, -1 if d else 0)]
            for j in range(length):
                children = []
                for x, s, num in states:
                    last = j == length-1
                    labels = [e for e in range(1, 3 if last else 7)
                              if ((x << e) % 3 == 1 if last
                                  else (x << e) % 9 in (4, 7))]
                    check(len(labels) == (1 if last else 2))
                    children.extend((((x << e)-1)//3, s+e, (num << e)+3**j)
                                    for e in labels)
                states = children
            check(len(states) == len({(s, num) for _, s, num in states}) == 2**(length-1))
            for x, s, num in states:
                check((y << s) - num == q*x)
            count += len(states)
        print(f"Cap six, length {length}, {count} lists over {q} targets.")


def two_blocks():
    """Use L=2, A=4 or 27. Keep the entire public history separate."""
    q, blocks = 9, 2
    uniform = F(1, q)
    law = defaultdict(F)
    counts = [0] * (blocks+1)

    def visit(j, branches, prefix):
        # A branch stores probability, hidden carry, sum A, physical positions,
        # and the sum of all edited block terms so far (exact rational).
        total = sum(p for p, *_ in branches)
        counts[j] += len(branches)
        if j == blocks:
            for p, carry, s, positions, number in branches:
                times = positions + (1+s,)
                check(all(0 < y-x <= 26 for x, y in zip((0,) + times, times)))
                root = sum(F(3**i, 1 << t) for i, t in enumerate(times))
                check(root == (1+3*number)/2)
                x = root + F(3**len(times), 1 << times[-1])
                previous = 0
                for t in times:
                    check(residue(x, 3) != 0)
                    x = ((1 << (t-previous))*x-1)/3
                    previous = t
                check(x == 1 and residue(number, q**blocks) == prefix)
                law[prefix] += p
            return
        dist = [F(0)]*q
        records = []
        for a in [4, 27]:
            choices = range(1, 4) if a == 4 else range(17, 27)
            for p, z, s, times, y in branches:
                for u in choices:
                    b = F(1, 1 << u) + F(3, 1 << a)
                    c = residue(z+b, q)
                    new_z = (1 << a)*(z+b-c)/q
                    check(new_z.denominator == 1)
                    if a == 4:
                        dist[c] += p/total/len(choices)
                    records.append((a, p/len(choices), new_z, s, times, y, u, b, c))
        check(sum(dist) == 1)
        keep = uniform/max(dist)
        groups = defaultdict(list)
        output = [F(0)]*q
        for a, p, new_z, s, times, y, u, b, c in records:
            outcomes = [(c, keep)] if a == 4 else [
                (d, uniform-keep*mass) for d, mass in enumerate(dist)]
            for d, weight in outcomes:
                check(weight >= 0)
                if not weight:
                    continue
                t = EDIT[(d-c) % q]
                physical = times + (1+s+2*t, 1+s+u)
                number = y + F(q**j, 1 << s)*(b+correction(t))
                check(residue(number, q**j) == prefix)
                output[residue(number, q**(j+1)) // q**j] += p*weight
                groups[(a, c, d)].append((p*weight, new_z, s+a, physical, number))
        check(all(mass*q == total for mass in output))
        for group in groups.values():
            digits = {residue(row[-1], q**(j+1)) for row in group}
            check(len(digits) == 1)
            visit(j+1, group, digits.pop())

    visit(0, [(F(1), F(0), 0, (), F(0))], 0)
    check(len(law) == q**blocks and set(law.values()) == {F(1, q**blocks)})
    print(f"Two-block test, {counts[-1]} positive histories, {len(law)} uniform classes.")


if __name__ == "__main__":
    constants()
    all_edits()
    two_blocks()
    cap_six()
