"""Finite exact cross-checks of the Digit lemmas in plan 006.

Run python3 checks/verify_digits.py. All probabilities have integer
numerators and known denominators. Tests of arithmetic progressions
compare full histograms, so they cover every observable in [0,1] on
the sampled endpoints. These computations only check finite examples.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, isqrt


MAX_BITS = 15
OFFSETS = 3


def orbit(x, n):
    """Actual shortcut trajectory, recording the latest bit at the low end."""
    w = 0
    for _ in range(n):
        w = 2*w + x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    return x, w


def word(n, w):
    """Closed sum for (count, numerator), independent of orbit evaluation."""
    p = z = 0
    for i in range(n):
        if w >> i & 1:
            z += 3**p << (n-i-1)
            p += 1
    return p, z


def periods():
    levels, by_count, reverse = [], [], []
    for n in range(MAX_BITS+1):
        size = 1 << n
        data = [word(n, w) for w in range(size)]
        levels.append(data)
        assert len(set(data)) == size  # Injective at fixed count.
        groups = [[] for _ in range(n+1)]
        for p, z in data:
            groups[p].append(z)
        by_count.append(groups)
        assert list(map(len, groups)) == [comb(n, p) for p in range(n+1)]
        assert sum(len(group)*(2*p-n)**2 for p, group in enumerate(groups)) == n*size
        indices = []
        for x in range(size):
            y, w = orbit(x, n)
            indices.append(w)
            p, z = data[w]
            assert size*y == 3**p*x + z
            assert x == (-z * pow(3**p, -1, size)) % size
        assert len(set(indices)) == size
        reverse.append(indices)
        # Every split, including empty first and last blocks.
        for m in range(n+1):
            r = n-m
            for x, (a, u) in enumerate(levels[m]):
                for y, (b, v) in enumerate(levels[r]):
                    assert data[x+(y << m)] == (a+b, (u << r) + 3**a*v)
    print(f"Complete periods through {MAX_BITS} bits, {2**(MAX_BITS+1)-1} words.")
    print("Affine identities, parity permutations, count moments, all splits and fixed-count injection passed.")
    return levels, by_count, reverse


def discrepancy(nums, h, witness=None):
    """Unnormalized supremum of a centered digit test on these numerators.

    For each lower residue the test triple lies in [-1,1]^3 and sums
    to zero. Subtract the median count from all three coefficients.
    The resulting upper bound max-min is attained by the signs +1,-1
    at a largest and a smallest count, with the third value zero.
    """
    d = 3**h
    bins = {}
    for z in nums:
        q, r = divmod(z, d)
        if r not in bins:
            bins[r] = [0, 0, 0]
        bins[r][q % 3] += 1
    value = 0
    for r, row in bins.items():
        hi, lo = max(row), min(row)
        value += hi-lo
        if witness is not None and hi != lo:
            witness[r+d*row.index(hi)] = 1
            witness[r+d*row.index(lo)] = -1
    if witness is not None:
        assert sum(witness.get(z % (3*d), 0) for z in nums) == value
    return value


def digit_counts(by_count):
    bias, total = [], []
    for n, groups in enumerate(by_count):
        # At offsets beyond the numerator range, injectivity makes
        # every lower-residue family a singleton.
        rows = []
        for p, nums in enumerate(groups):
            largest = max(nums)
            row = []
            for j in range(MAX_BITS+OFFSETS):
                value = (discrepancy(nums, p+j) if 3**(p+j) <= largest else len(nums))
                assert 0 <= value <= len(nums)
                row.append(value)
            rows.append(row)
        bias.append(rows)
        total.append(list(map(sum, zip(*rows))))
        if n in (0, 5, 10, MAX_BITS):
            print(f"Centered discrepancy numerators at n={n}, denominator {1 << n}, "
                  f"offsets 0..{OFFSETS-1}: {total[n][:OFFSETS]}")
    return bias, total


def blocks(levels, bias, total):
    products = strict = spacers = 0
    for N in range(MAX_BITS+1):
        for n in range(N+1):
            m = N-n
            # Preserve both counts before forgetting their split.
            pairs = defaultdict(list)
            if N <= 10:
                for w, (_, z) in enumerate(levels[N]):
                    a = levels[m][w % (1 << m)][0]
                    b = levels[n][w >> m][0]
                    pairs[a, b].append(z)
            for j in range(OFFSETS):
                rhs = [0]*(N+1)
                for a in range(m+1):
                    for b in range(n+1):
                        bound = bias[m][a][b+j] * bias[n][b][j]
                        if pairs:
                            assert discrepancy(pairs[a, b], a+b+j) <= bound
                        rhs[a+b] += bound
                for p, bound in enumerate(rhs):
                    assert bias[N][p][j] <= bound
                    products += 1
                    strict += bias[N][p][j] < bound
                assert sum(rhs) == sum(total[m][b+j]*bias[n][b][j] for b in range(n+1))
                assert total[N][j] <= sum(rhs) <= total[n][j] << m
                for r in range(m+1):
                    for length in range(m-r+1):
                        left = (length+1)*total[N][j]
                        right = 2*sum(total[r][:n+length+j+1])*total[n][j]
                        assert left <= right << (N-r-n)
                        spacers += 1
    assert strict > 0
    # Omitting the right count from the left offset can break the claim.
    wrong = sum(bias[4][a][0]*bias[6][5-a][0] for a in range(5))
    assert bias[10][5][0] == 81 > wrong == 80
    print("At split 4+6 and count 5, deleting the offset shift would require 81 <= 80.")
    # Sum of spacer probabilities for a fixed count. Count by the
    # position of the (p+1)-st one in an l-bit string.
    for l in range(1, 65):
        for p in range(l+1):
            s = sum(comb(t, p) << (l-1-t) for t in range(p, l))
            assert s == sum(comb(l, i) for i in range(p+1, l+1))
            assert s <= 1 << l
    print(f"{products} count-resolved product bounds ({strict} strict), {spacers} spacer bounds.")
    print("Separate block counts through 10 bits and exact spacer mass identities through 64 bits passed.")


def moments(by_count):
    # Upper dyadic rounding of every square root, using integer square
    # roots only. Include a depth with a nonempty L>20 tail.
    peak = Fraction(0)
    for n in range(17):
        size = 1 << n
        nums = ([z for group in by_count[n] for z in group] if n <= MAX_BITS
                else [word(n, w)[1] for w in range(size)])
        scale = 1 << 16
        upper = sum(1 + isqrt((z << (32-n))-1) for z in nums if z)
        assert upper <= 20*scale*size
        peak = max(peak, Fraction(upper, scale*size))
        for L in (1, 2, 3, 5, 11, 16, 21, 24, 32):
            tail = sum(z > L*L*size for z in nums)
            assert L*tail <= 20*size
            if n == 16 and L == 21:
                assert 0 < tail < size
                print(f"Numerator tail at n=16 and L=21: {tail}/{size}.")
    print(f"Square-root means through 16 bits bounded above by {peak}.")

    # For each retained count choose maximizing tests after truncation.
    # Verify orthogonality over a full period and charge the retained
    # square moment to the entire integer interval through the cutoff.
    trials = dropped = 0
    for n in (6, 9, 12, MAX_BITS):
        size = 1 << n
        L = 3
        cutoff = L*L*size
        for p, nums in enumerate(by_count[n]):
            kept = [z for z in nums if z <= cutoff]
            dropped += len(nums)-len(kept)
            for k in range(1, 5):
                period = 3**(p+k)
                if period > size:
                    continue
                test_sum = [0]*period
                diagonal = bias_sum = 0
                for j in range(k):
                    test = {}
                    bias_sum += discrepancy(kept, p+j, test)
                    d = 3**(p+j)
                    assert all(sum(test.get(r+a*d, 0) for a in range(3)) == 0 for r in range(d))
                    assert all(abs(x) == 1 for x in test.values())
                    diagonal += len(test)*(period//(3*d))
                    for i in range(period):
                        test_sum[i] += test.get(i % (3*d), 0)
                square = [x*x for x in test_sum]
                assert sum(square) == diagonal <= period*k
                q, rem = divmod(cutoff+1, period)
                interval = q*diagonal + sum(square[:rem])
                assert sum(square[z % period] for z in kept) <= interval
                assert interval <= (cutoff+1+period)*k <= 3*cutoff*k
                assert sum(test_sum[z % period] for z in kept) == bias_sum
                assert 2*n*L*bias_sum <= n*n*len(nums) + 3*L**4*k*size
                trials += 1
    assert dropped > 0
    print(f"{trials} truncated second-moment checks at L=3, {dropped} words removed overall.")


def tv_numerator(row, whole, q):
    """TV times the common denominator, scaling the first counts by q."""
    assert q*sum(row.values()) == sum(whole.values())
    return sum(max(0, q*c-whole[x]) for x, c in row.items())


def progressions(levels, reverse, total):
    tests = positive = nontrivial = lifted = 0
    examples = {}
    # Include zero-length prefixes, stride one, both extreme starts
    # in each period, and empty rows (the average then equals zero).
    cases = [(t, g, (0, 1, 2, 5)) for t in range(10) for g in range(4)]
    cases += [(11, 1, (16,)), (13, 1, (8,))]
    for t, g, lengths in cases:
        q, size = 3**g, 1 << t
        dsum = sum(total[t][:g])
        data = levels[t]
        steps = [3**(p+g) for p in range(t+1)]
        inverse = [pow(size, -1, step) for step in steps]
        # Direct simulation includes one extra representative per class.
        joint = [(data[w][0], y) for x in range(q*(size*max(lengths)+1))
                 for y, w in [orbit(x, t)]]
        ends = [y for _, y in joint]
        projected = []
        union = Counter()
        for b in range(q):
            row = Counter()
            for p, z in data:
                row[p, (z+3**p*b) % steps[p]] += 1
            projected.append(row)
            union.update(row)
        for b in range(q):
            assert tv_numerator(projected[b], union, q) <= q*dsum
            assert projected[b] == Counter(
                (p, (z+3**p*b) % steps[p]) for (p, z), c in projected[0].items()
                for _ in range(c))
        for M in lengths:
            count = size*M
            whole = Counter(ends[:q*count])
            joint_whole = Counter(joint[:q*count])
            rows, pooled = [], Counter()
            for b in range(q):
                # Least-residue prediction before any endpoint simulation.
                predicted = Counter()
                joint_row = Counter()
                for (p, z), multiplicity in projected[b].items():
                    start = (inverse[p]*z) % steps[p]
                    assert (size*start-z) % steps[p] == 0
                    for i in range(M):
                        predicted[start+steps[p]*i] += multiplicity
                        joint_row[p, start+steps[p]*i] += multiplicity
                rows.append(predicted)
                pooled.update(predicted)

                # Reconstruct the matching word and progression independently.
                for u in range(size):
                    x = b+q*u
                    p, z = data[reverse[t][x % size]]
                    y = ends[x]
                    step = steps[p]
                    r = (inverse[p]*(z+3**p*b)) % step
                    assert size*y == z + 3**p*x
                    # Stronger than allowing one row shift. A value below
                    # q*2^t stays below the corresponding scaled bound.
                    assert 0 <= y == r < step
                    lifted += 1
                    for i in range(M):
                        assert ends[x+q*size*i] == y+step*i
                # The clock must retain the count together with the endpoint.
                assert joint_row == Counter(joint[b:q*count:q])
                assert tv_numerator(joint_row, joint_whole, q) <= q*M*dsum
                actual = Counter(ends[b:q*count:q])
                assert actual == predicted
                # Both b and b+q occur, testing the entire allowed range.
                for start in (b, b+q):
                    sample = Counter(ends[start:start+q*count:q])
                    assert tv_numerator(sample, actual, 1) <= 1
                    tv = tv_numerator(sample, whole, q)
                    assert tv <= q*((start >= q) + M*dsum)
                    tests += 1
                    if count:
                        positive += 1
                        nontrivial += (start >= q) + M*dsum < count and g > 0
                        if t > 9:
                            examples[t, g, M] = max(examples.get((t, g, M), 0), tv)
                    else:
                        assert not whole and not sample and not predicted
            assert pooled == whole
            for row in rows:
                assert tv_numerator(row, pooled, q) <= q*M*dsum
    assert lifted and nontrivial
    # Negative control for a one-term shift when t=0, q=3 and b=2q.
    outside = Counter(orbit(6+3*i, 0)[0] for i in range(2))
    first = Counter(orbit(3*i, 0)[0] for i in range(2))
    assert tv_numerator(outside, first, 1) == 2
    print(f"{tests} progression samples, {positive} nonempty, {lifted} exact row checks.")
    print(f"{tests//2} joint odd-count and endpoint histograms with transfer bounds.")
    print(f"{nontrivial} nontrivial transfer bounds at strides greater than one.")
    for (t, g, M), tv in examples.items():
        den = 3**g*M*(1 << t)
        bound = 3**g*(1 + M*sum(total[t][:g]))
        print(f"t={t}, g={g}, M={M}, maximum TV {tv}/{den}, one-term bound {bound}/{den}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so all assertions are active.")
    words, groups, indices = periods()
    bias, total = digit_counts(groups)
    blocks(words, bias, total)
    moments(groups)
    progressions(words, indices, total)
