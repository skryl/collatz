"""Check arithmetic budgets, interrupted pairs and actual parity cylinders."""

from itertools import combinations, product

from verify_fair import shortcut


def valuation(g):
    assert g >= 1
    if g & 1:
        return 1
    return 2 + (g & -g).bit_length() - 1


def test_cost():
    weights = [0]
    for g in range(1, 65537):
        v = valuation(g)
        x = pow(3, g, 2**24) - 1
        assert x and x % 2**v == 0 and (x >> v) & 1
        weights.append(weights[-1] + 2 * (v + 2))
        assert weights[-1] <= 9 * g

    def cost(b, g):
        return 6 * b * (g + weights[g] + weights[g + b])

    cases = 0
    for b in (1, 2, 3, 13, 127, 128, 257, 1024, 4096):
        for g in range(b, 32769):
            t = 6 * b * (1 + weights[g + b] - weights[g - b])
            assert t + cost(b, g - b) <= cost(b, g) <= 114 * b * (b + g)
            for a in (1, b, b + 97):
                log_term = (g + a + b).bit_length()
                assert cost(b, g + a) <= cost(b, g) + 114 * b * (a + log_term)
            cases += 1
    print(f"Verified 65536 valuations and {cases} local exit budgets.")


def advance(u, bit):
    g, x = u
    x += 3**g * bit
    return g + (x & 1), shortcut(x)


def pair_move(g, c, e):
    # c is the signed offset of the high point from 3^g times the low one.
    assert g > 0
    if c % 2 == 0:
        return g, (3 * c + 1 - 3**g) // 2 if e else c // 2
    if e:
        return g - 1, (c - 3**(g - 1)) // 2
    return g + 1, (3*c + 1) // 2


def test_trial():
    # Enumerate both driving bits along the trial, stopping immediately at
    # either type of interruption. No simulation of unobserved suffixes.
    events = dict(low=0, high=0, merge=0, tie=0, late=0)
    for charges in combinations(range(5), 3):
        for offsets in product(range(1, 6), repeat=3):
            initial = tuple(zip(charges, offsets))
            for b in (1, 2, 3):
                mid = max(b, charges[-1] - charges[0])
                stack = [(initial, 0)]
                while stack:
                    states, t = stack.pop()
                    if len(set(states)) < 3:
                        events["merge"] += 1
                        continue
                    if len({g for g, _ in states}) < 3:
                        events["tie"] += 1
                        continue
                    left, _, right = states
                    assert left[0] < states[1][0] < right[0]
                    g = right[0] - left[0]
                    if g <= mid - b or g >= mid + b or t == 8:
                        events["low" if g <= mid - b else "high" if g >= mid + b else "late"] += 1
                        continue
                    c = right[1] - 3**g * left[1]
                    for bit in (0, 1):
                        lifted = tuple(advance(u, bit) for u in states)
                        e = (left[1] + 3**left[0] * bit) & 1
                        g1, c1 = pair_move(g, c, e)
                        assert g1 == lifted[-1][0] - lifted[0][0]
                        assert c1 == lifted[-1][1] - 3**g1 * lifted[0][1]
                        stack.append((lifted, t+1))
    assert min(events.values()) > 0
    print("Terminal prefixes from all trials", events)


def pair(n, k):
    g = 0
    for _ in range(k):
        g += n & 1
        n = shortcut(n)
    return g, n


def test_lifts():
    checked = 0
    for k in range(1, 12):
        for r in range(1, 2**k+1):
            base = [pair(r+i, k) for i in range(12)]
            for z in (0, 1, 7, 301):
                for i, (g, n) in enumerate(base):
                    assert pair(r+i+2**k*z, k) == (g, n+3**g*z)
                    checked += 1
    print(f"Verified {checked} exact affine lifts including the last representative.")


if __name__ == "__main__":
    test_cost()
    test_trial()
    test_lifts()
