# A tensor approach to Collatz

This is an independent Lean project on the `tensor` branch. Its goal is to
study how carries and boundary conditions restrict long Collatz trajectories.
The conjecture remains open.

**Main results.** The [two word tests](notes/Words.md) are equivalent
to ordinary Collatz in Lean. The [rate theorem](notes/Rate.md) gives
an obstruction to making the survival contraction vanish early. On
every interval of $2^k$ starts, at $k+r$ shortcut steps with
$r=\lfloor\epsilon k\rfloor$ and $0<\epsilon<1/256$, the rank of
the live channel has base-two logarithm

$$
 Hk-(1-H)r+o(k), \qquad H=h_2(\log_3 2)=0.9499555\ldots .
$$

This paper proof uses [bounded high moments](notes/HighMoments.md).
The Lean modules and the [integer checks](checks/README.md) verify
specific ingredients. The rate calculation uses the Subspace Theorem
and has no practical threshold for a given input.

**Counting visits.** The [fourth-moment estimate](notes/Parallel.md)
limits how often a nonrepeating trajectory can visit $[1,X]$, even
when its excursions are unrestricted. The bound $O(X^{0.9349})$
also holds for the union of all periodic points. For either set the
sum of the $-187/200$ powers of its members is bounded by an absolute
constant. [Visits.lean](Collatz/Visits.lean) verifies the height
reduction and numerical exponents. The paper argument uses an exact
[convolution check](checks/fourth.cpp) and the Subspace Theorem.

**Relative survival.** The [relative count](notes/Relative.md)
recovers the leading factor at a smaller, unspecified positive delay.
For $N$ steps and an interval of $2^{N-d}$ starts with $0\le d\le cN$,
the number still at or above their own starting height is
$(1+o(1))2^{-d} f_N$, where $f_N$ is the exact number of safe
length-$N$ parity words. The argument also controls every short
[continuation](notes/Relative.md#4-the-next-bits-on-actual-surviving-trajectories)
of this ensemble. It uses an ineffective analytic estimate.

The [same Fourier argument](notes/Spread.md) gives a proposed
[solution of Rees's first uniformity question](notes/Rees.md)
for geometric division counts. The statement concerns a random
finite input. [Raw](Collatz/Raw.lean), [ExactLift](Collatz/ExactLift.lean),
[Continuation](Collatz/Continuation.lean) and
[Resonance](Collatz/Resonance.lean) verify integer identities.
The full probability arguments have not been formalized or independently
reviewed.

The ordinary map sends an odd positive integer $n$ to $3n+1$. The shortcut
map $T$ folds the next halving into that step. Both maps halve even inputs.
[Orbit.lean](Collatz/Orbit.lean) proves the two clocks agree on reaching 1
and reduces the ordinary conjecture to strict descent under the shortcut map.

$$
\forall n>1,\quad \exists k,\qquad T^k(n)<n.
$$

The time $k$ may depend on $n$. The target of the tensor construction is to
eliminate every trajectory that stays above its starting height forever.

Build with `lake --wfail build` using the version in [lean-toolchain](lean-toolchain).
Only the Lean standard library is required.

## The arithmetic network

[Cells.lean](Collatz/Cells.lean) implements a tensor with four wires. The two
binary wires carry $d,p$ and the two ternary wires carry $a,h$. An entry is
1 exactly when

$$3d+a=2h+p.$$

Each of the six input pairs has one output pair and vice versa. The
deterministic representation keeps just that entry. Feed the input bits
from low to high. Each bit passes through the current string of ternary
digits, high trit first. It emits a parity bit. If that bit is 1, append a 2
to the low end of the new ternary string. For instance, at the first three
cuts for input 11 the labels are

| Bits read | Next input bit | Parities so far | Ternary carry | Unread quotient | Actual height |
| ---: | ---: | --- | --- | ---: | ---: |
| 0 | 1 | empty | empty | 11 | 11 |
| 1 | 1 | 1 | 2 | 5 | 17 |
| 2 | 0 | 11 | 22 | 2 | 26 |
| 3 | 1 | 110 | 11 | 1 | 13 |

The parity string is in time order. The carry is written in base 3.
[Boundary.lean](Collatz/Boundary.lean) proves that when $n=r+2^k q$ with
$0\le r<2^k$, the first $k$ parities depend only on $r$. Every word occurs
exactly once among these residues. If the word contains $s$ ones then

$$T^k(n)=b+3^s q,\qquad b=T^k(r)<3^s.$$

The proofs `scan_exact` and `output_exact` connect the local cells to this
identity with no cutoff on $n$ or $k$.

## Which contraction would prove Collatz?

[Survival.lean](Collatz/Survival.lean) adds a comparison with the original
input at every cut. Define

$$W_k(n)=\prod_{j=1}^k [T^j(n)\ge n],\qquad
Z(L,k)=\sum_{2^{L-1}\le n<2^L}W_k(n).$$

The open channel also keeps the terminal height, with entries
$W_k(n)[T^k(n)=m]$. All terms are nonnegative. Thus a zero contraction
excludes every survivor. The theorem `conjecture_iff_Z` proves exactly

$$\text{Collatz}\quad\Longleftrightarrow\quad
\forall L\ge 2,\ \exists k,\ Z(L,k)=0.$$

For example, 11 drops to 10 on step 5, so its row is zero from then on.
There is no assumption that the first $L$ steps suffice. After all the
input bits are consumed, every additional bit fed to the network is zero.
This boundary condition matters because unrestricted parity words admit
arbitrarily long growing paths.

Run `./verify.sh` to build, replay the Lean declarations and check the
exported proofs and their dependencies with the independent checker.

## Results about cuts

[Which information can a cut forget?](notes/Cuts.md) derives an exact
compression of the survival matrix across an input cut, a bound on
collisions in the open channel, and a rigorous lower bound on the time
needed for $Z$ to vanish. In particular, $k=L$ never suffices.

The [two-column result](notes/Gap.md) strengthens the compression. Every
positive high part gives exactly the same survival column. Lean checks
this for $1\le k\le 10^{15}$ and arbitrary inputs. A paper argument
using Baker–Wüstholz handles larger $k$. The one column where all unread
bits are zero still contains the unresolved cases.

## A criterion for escape

[The parity-only test](notes/Escape.md) proves that a start tends to
infinity exactly when some suffix has $3^{s_j}\ge2^j$ at every prefix.
A weighted contraction and an injection bound make the cumulative effect
of the added ones uniformly small far out on a nonrepeating trajectory.
[Split.lean](Collatz/Split.lean) proves that the two remaining tasks are
to force a deficient prefix from every positive integer and to rule out
cycles through values greater than two.

[Two word tests](notes/Words.md) give the same targets using just the
counts and offsets of binary words. The Lean theorem
[`conjecture_iff_words`](Collatz/Criteria.lean) connects the tests to
ordinary Collatz. Neither universal condition is assumed in the proof.

## A rank test for a single orbit

[The Hankel criterion](notes/Hankel.md) uses just the sequence
$Y_j=3^{j-s_j}$, where $s_j$ is the number of odd inputs by time $j$.
If an orbit escapes, the matrix with entries $Y_{i+j}$ for
$0\le i\le R$ and $0\le j\le N-R$ has rank $R+1$ whenever

$$
            N-R\ge R(R+1)/2,\qquad 2^N>10^R x_0.
$$

The symmetric square of a short linear recurrence forces a periodic
prediction of the parity bits. [Hankel.lean](Collatz/Hankel.lean)
checks the arithmetic step that makes the prediction agree with the
actual orbit. Showing that every orbit eventually has a rank defect
under these conditions would rule out escape.

The [sparse error estimate](notes/Defects.md) treats a fixed
number of changes between periodic patterns. Following such blocks
for $N$ steps, with total pattern length $o(N)$, needs at least
$N-o(N)$ input bits on a nonrepeating trajectory. For any fixed
shift $p$, the number of places where the parity differs from the
parity $p$ steps later must grow faster than $\log N$ on an escape.
[Defects.lean](Collatz/Defects.lean) checks the integer identities
and the summation over cuts. The paper proof uses the Subspace Theorem.

## How long can a path stay between two heights?

[The two-wall bound](notes/Corridor.md) uses the order of actual
trajectory heights. For $M>1$ and $2M<2^k$, no path can stay inside
$[M,3M]$ for $2k+1$ steps. Thus if an orbit from $n>1$ ever stays
at or below $3n$ for one window of that length with $2n<2^k$, it
has descended by the end of the window. Lean verifies this
[alternative criterion](Collatz/Exit.lean). Finding such a window
for every start is still open.

[The longer-window result](notes/LongWindows.md) uses the Hankel
criterion and the binary wire. For example, a trajectory can stay
in $[M,10M/3]$ for at most $O(M^{0.0037})$ steps. For an upper wall
slightly greater than $3M$, with the excess ratio tending slowly
to zero as specified in the note, the bound is $O((\log M)^2)$.
These are paper proofs for arbitrary starting points inside the band.

## A restriction on the cycle diagonal

[The eight-term argument](notes/Eight.md) gives the strongest
range bound here. If a nontrivial positive shortcut cycle has
minimum $m$ and maximum $b$, then

$$
          b>\frac{1024}{243}m-\frac{m^{1-1/1024}}{1000}>4.212m.
$$

In a narrower cycle, a ternary carry read backward would force
all sums of eight states in a short phase interval to be distinct
up to order. The binary wire has too few variable bits to encode
that many distinct sums. [Backward.lean](Collatz/Backward.lean)
checks the carry bound and [Wide.lean](Collatz/Wide.lean) verifies
that every $1<n<2^{35}$ leaves $[n,1024n/243]$ within 53 steps.
The general argument is on paper with [integer certificates](checks/README.md#range-of-a-cycle).

[The thirteen-term argument](notes/Sumset.md) first got the ratio
above 3.999. It uses the order of time to isolate blocks of local
parity changes and the order of logarithmic phase to rule out
collisions. [Sums.lean](Collatz/Sums.lean) checks its block arithmetic.

[The cycle range proof](notes/CycleRange.md) rules out a nontrivial
positive shortcut cycle with maximum at most $13/4$ times its minimum.
It uses a count of the bits left undetermined by the height and an
explicit integral estimate separating powers of two and three.
[Wide.lean](Collatz/Wide.lean) checks the final finite range. Every
$1<n<2^{64}$ leaves $[n,13n/4]$ in at most 73 shortcut steps.
[Integer certificates](checks/cycle_gap.py) check the numerical
inequalities in the argument for larger inputs.
The [occupation estimate](notes/HighVisits.md) goes further. More
than one step in 10,000 of a hypothetical nontrivial cycle must
be spent strictly above $13/4$ times its minimum, no matter how
large the excursions are.

## How large is the open channel?

[The width calculation](notes/Width.md) proves a sharp order of growth
on paper for the rank with $k$ free input bits and $k$ steps. It is
$2^{Hk}/k^{3/2}$ up to constant factors, with $H=0.9499555\ldots$.
[Width.lean](Collatz/Width.lean) verifies finite upper and lower bounds
on the number of distinct live endpoints. The same paper argument yields
a summability constraint at the exponent $H$ for every escaping trajectory.

## Finite checks

The [40-bit scan](checks/README.md) found a first descent within 550
shortcut steps for every $2\le n<2^{40}$. This upper bound is a C++
computation. Lean separately [verifies two witnesses](Collatz/Records.lean),
including the 34-bit start 12,235,060,455 whose first descent at step 547
rules out the cutoff $16L$. Run `python3 checks/check.py` for independent
small checks and a replay of every listed witness.

## Beyond the last free bit

[The first steps after the input runs out](notes/Overrun.md) gives a
paper estimate at time $k+\lfloor\epsilon k\rfloor$ for an interval of
$2^k$ inputs. The worst interval has rank exponent
$H-(1-H)\epsilon+o(\epsilon)$ as $\epsilon$ decreases to zero. The
upper bound applies to the interval beginning at zero, while the lower
bound averages over translations. The argument uses a
[local parity swap](Collatz/Swap.lean) proved in Lean and the
Subspace Theorem, which gives no usable finite threshold here.

[A sharper estimate](notes/MixedMoments.md) reduces the error in that
exponent to $O(\epsilon e^{-c/\epsilon})$ for some $c>0$. The key
[integer split](Collatz/Fragment.lean) projects an equality of sums
onto independent binary and ternary constraints with matching scales.
This result concerns a fixed small proportion of extra steps.

[Many surviving rows in every interval](notes/Uniform.md) gives the
two-sided rate for **each** interval, including the bit-length blocks
in $Z$. For all sufficiently small fixed $\epsilon>0$ and all large $k$,
write $r=\lfloor\epsilon k\rfloor$. Then

$$
 \log_2 Z(k+1,k+r)=Hk-(1-H)r+O(r e^{-c/\epsilon}).
$$

The same estimate holds for the rank of the live channel on those
inputs. The paper proof couples two ternary labels and moves groups
of odd steps to correct the mismatching digits. Lean checks the
[local edit](Collatz/Steering.lean), the [budget and safety bounds](Collatz/Shift.lean)
and the [transfer to an arbitrary interval](Collatz/Window.lean).
The asymptotic counting argument is on paper and its threshold is
ineffective. These lower bounds still allow every row to vanish later.


[The exact asymptotic rate](notes/Rate.md) removes the error in the
exponent for every fixed $0<\epsilon<1/256$. It uses the
[256th moment](notes/HighMoments.md) of the two tilted distributions.
[Projection.lean](Collatz/Projection.lean) checks the inequality
relating fine to coarse residues. [Decay.lean](Collatz/Decay.lean)
verifies the induction once the moment recurrence is supplied. The
Fourier argument giving the recurrence is on paper. In particular,

$$
 \lim_{k\to\infty}\frac{\log_2 Z(k+1,k+\lfloor\epsilon k\rfloor)}{k}
 = H-(1-H)\epsilon .
$$
