# 018 · Synchronous collisions and sampling

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](017-a-harmonic-identity-for-one-parity.md)

## 1. Turn the phase calculation into a coverage test

Continue the [time-shift work](016-time-shifts-and-late-parities.md) with two independent uniform starts through $X$. At shortcut time $m$ count ordered pairs with the same endpoint, including the diagonal. This statistic increases with $m$. Compare the density at a deterministic deadline to the density of pairs that ever agree at equal times. Use the finite set of pairs to justify the choice of one possibly very large deadline.

For a periodic state $y$ of positive period $d$ the predicted late mass is its basin density divided by $d$. The target for a pair is the sum of the squares of these masses. Separate the contributions from the main cycle, possible other cycles and components escaping to infinity. Seek uniformity up to arbitrary deadlines and integer criteria that avoid testing which states are periodic. Verify the comparison in Lean and test it on the exact distribution of endpoints.

## 2. Strengthen the exclusion tests

Use the fact that late mass on any fixed cycle is spread over its phases. Compare coincidence at equal times to coincidence with one or more allowed time offsets. Look for an observable distinguishing no additional cycles from no escape, and for quantitative consequences of the shortest possible nontrivial cycle. Analyze the limiting law of the first equal-time meeting and the error caused by retaining only finitely many times. Apply the same reasoning to joint observations of both maps.

In parallel, study the change in the [finite image](../notes/CollatzImages.md) when a binary period is extended or translated. Count only labels with a large odd count. Identify which starts can account for the excess and whether bounds uniform over cuts would rule out counterexamples. Prove the finite estimates and isolate any open sublinear estimate.

## 3. Shorten the averaging range

Develop a version of the [harmonic argument](017-a-harmonic-identity-for-one-parity.md) on an interval of ratio three. Multiplication by two and reduction by powers of three preserve the normalized logarithmic sample. Compare nearby clock times by a balanced merger of two arithmetic progressions. Another route is to iterate the progression estimate for an arbitrary observation of the endpoint, preserving the two affine rescalings and summing the errors down to a fixed small scale.

Use this to study the parity of the shortcut endpoint at one time, with ordinary sampling as the main target. Control the contribution of paths that have yet to meet a prescribed finite set. Keep the dependence on the angular position of the sample in logarithmic coordinates when changing weights. Test proposed estimates on hypothetical escaping or periodic components. Seek cancellation in the selected parity words and the Fourier recurrence independently.

## 4. Check what remains

Lead with the coverage estimate and continue the other active approaches. Record theorems with their quantifiers, numerical evidence and unproved steps separately. For Lean results include statement audits, all inputs, clean builds and kernel checks. A limit parametrized by the density of the basin of 1 is an intermediate result until it forces that density to be 1.
