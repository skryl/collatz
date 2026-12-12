# Exactly how close can a Collatz preimage be?

[Plan 033](../plans/033-inverse-errors-and-rotation-tests.md) · [Uniform cost](CollatzFiniteSlope.md) · [Forced paths](CollatzForcedPaths.md) · [Multiple preimages](CollatzInverseQuantiles.md)

Let $T$ be the shortcut map and $N_t(x)$ the number of odd inputs in the first $t$ steps. Call a positive integer a unit if it is coprime to three. For $T^t x=y$ and $N_t(x)=j$ the numerator
$$
               e=2^t y-3^j x
$$
is nonnegative. Thus $e<2^m$ places the start in
$$
              \left(\frac{2^t y-2^m}{3^j},\,\frac{2^t y}{3^j}\right].       \tag{1}
$$
The length of this interval is independent of $t$. Require both $x$ and $y$ to be units.

Write $w_j$ for the least time at which every unit has a preimage with exactly $j$ odd inputs. This is the [worst cost](../formal/Collatz/CarryRoots.lean) for a legal inverse word, since spare steps can be spent doubling. Write $r_j$ for the least $m$ such that at time $t=m$ every unit has such a preimage with $e<2^m$. Let $\kappa=1.64179412\ldots$ solve
$$
                 \kappa\ln\kappa-(\kappa-1)\ln(\kappa-1)=\ln3 .
$$

**Theorem 1.** For each pair $j,m$ the following conditions are equivalent.

* $r_j\le m$.
* At **some** common time $t$, every sufficiently large unit $y$ has a preimage as in (1).
* At **every** time $t\ge m$, every unit $y$ has a preimage as in (1).
* At time $m$ the test succeeds on the units $y<3^{j+1}$ using only starts $x<3\cdot2^m$.

Moreover $w_j\le r_j$, with $w_j>\kappa j$ for $j>0$, and
$$
                        \lim_{j\to\infty} r_j/j=\kappa .            \tag{2}
$$
Consequently for $m=\lfloor cj\rfloor$ even the second condition at a single positive $j$ requires $c>\kappa$. Every such $c$ works for all sufficiently large $j$.

**Theorem 2.** For every positive integer $N$,
$$
        554\,\#\{1\le j\le N:r_j\le w_j+6\}>N.                     \tag{3}
$$

Both theorems and the following implication for failed intervals have [Lean proofs](../formal/Audit.lean). A separate [paper argument](CollatzInverseQuantiles.md) treats the number of preimages, error quantiles and a bound outside an exceptional set of arbitrarily small density. The [four-bit](CollatzCompatibleGaps.md) and [three-bit](CollatzThreeBits.md) theorems sharpen (3) using additional constraints at adjacent depths.

## 1. An exact finite test

Each odd input at position $i$, starting at zero, adds $2^i$ to the numerator after multiplying the preceding numerator by three. An even step leaves it unchanged. If $t=m+s$ and $e<2^m$, every input from position $m$ on must be even. Hence at time $m$ the same start reaches $2^s y$ with unchanged numerator. Conversely appending these even steps preserves both $j$ and $e$. See [cutting the word](../formal/Collatz/ForcedCut.lean).

At time $m$, replace a start by $u=x\bmod (3\cdot2^m)$. This keeps $j,e$ and the unit condition, changing the terminal value by a multiple of $3^{j+1}$. Since $u<3\cdot2^m$ and $e<2^m$,
$$
                     T^m u=(3^j u+e)/2^m<3^{j+1}+1 .
$$
If its residue is a unit it is therefore the least positive representative. Conversely one can lift the start by $3\cdot2^m k$ to increase the target by $3^{j+1}k$. This proves the finite test. It works even when we start with solutions only at sufficiently large unit targets at time $m+s$, since multiplication by $2^s$ permutes the unit classes. A common time $t<m$ also suffices by applying the hypothesis to $2^{m-t}y$ and appending even steps. The condition is monotone in $m$. The [Lean test](../formal/Collatz/ForcedTable.lean) is executable.

The lower bound follows by forgetting the numerator restriction at time $m$. The [uniform cost theorem](../formal/Collatz/CarryEndpoint.lean) gives $w_j/j>\kappa$ for all positive $j$ and convergence to $\kappa$.

For the converse take a fixed block with $r$ odd steps at cost $s=w_r$. Then $2^s>3^r$. The [repeated block estimate](../formal/Collatz/ForcedBlocks.lean) gives preimages with $rk$ odds at time $sk$ and numerator at most $C2^{sk}$ for one fixed $C$. For $j=rk+a$ with $0\le a<r$, allow $4r$ steps for the last $a$ odd inputs. Their numerator is bounded by some $H$ depending only on $r$, by periodicity in the start with period $2^{4r}$. Extra time can be spent on final even steps. Compose backwards from the target, constructing the remainder first. The combined numerator is at most
$$
                       2^{sk}(3^a C+H).
$$
Thus $r_j\le s\lfloor j/r\rfloor+K_r$ for a fixed $K_r$. Take $r$ so large that $s/r<c$ to get (2). The [proof in Lean](../formal/Collatz/ForcedApprox.lean) also gives the bound simultaneously for all $t,m\ge\lfloor cj\rfloor$.

## 2. Six extra bits at a positive fraction of the depths

Write $P_j=2^{w_j}$, $f_0=0$ and $f_{j+1}=3f_j+P_j$. At every feasible target and time one can obtain
$$
                                e\le 8f_j.                        \tag{4}
$$
Indeed at the first reverse odd move, with $j+1$ odds and $t$ steps remaining, leave at most $w_j+3$ steps. If $t\ge w_j+4$, first spend $t-w_j-4$ steps on doubling, then use a legal gap of at most four. This leaves at least $w_j$ steps. Otherwise take the first gap of any feasible inverse word. With $u$ steps left the contribution of this move to $e$ is $2^u$, and the rest contributes at most $3\cdot8 f_j$ by induction. This is [the remainder estimate](../formal/Collatz/ForcedRemainder.lean), also used in [the quantile argument](CollatzInverseQuantiles.md) §4.

Call $j$ good if $r_j\le w_j+6$ and put $V_j=\max(f_j,8P_j)$. Then $V_0=8$ and always $V_{j+1}\le16V_j$, since $w_{j+1}\le w_j+4$. If $j+1$ is bad then $V_{j+1}=f_{j+1}\le(25/8)V_j$ by (4) and Theorem 1. This last factor alone is too large since $\log_2(25/8)>\kappa$.

Suppose $j+1,j+2$ are both bad. The powers of two $P_j,P_{j+1}$ allow only two cases.

* If $P_{j+1}\le2P_j$ then $V_{j+2}=3V_{j+1}+P_{j+1}\le(77/8)V_j$.
* If $P_{j+1}\ge4P_j$ then $32P_j\le V_{j+1}\le3V_j+P_j$. Hence $V_{j+1}\le(96/31)V_j$ and $V_{j+2}\le(300/31)V_j$.

In either case $V_{j+2}^{80}\le2^{262}V_j^{80}$. With one good depth the factor before taking powers is at most $50$, with two at most $256$. Their eightieth powers are at most $2^{452},2^{642}$ respectively. Pair successive depths, leaving depth one by itself if necessary. It is good by (4). With $G_N$ good depths this gives
$$
                2^{240+80w_N}\le V_N^{80}\le 2^{240+131N+190G_N}.
$$
Use $w_N/N>\kappa>111532/67933$ for (3). The [pair estimate](../formal/Collatz/ForcedSix.lean) uses only integer arithmetic until this last comparison.

## 3. Which targets inherit failure?

If every integer in $(n,n+D]$ fails to reach 1, then for every $j$, every $t\ge r_j$ and every unit $y$ with
$$
                   3^j n+2^{r_j}\le 2^t y\le3^j(n+D),
$$
the target $y$ also fails. Indeed (1) places its preimage in $(n,n+D]$. The [formal statement](../formal/Collatz/ForcedInterior.lean) also allows a larger certified bit budget $m\le t$ in place of $r_j$. The outstanding question is whether these simultaneous failure labels can occupy a positive fraction of the critical windows.

## 4. Exact computations

The [integer program](../checks/verify_inverse_error.cpp) gives $r_j=w_j$ for $1\le j\le18$. At $j=18$ both are 41 and the maximum of the minimal numerators is $1\,161\,973\,903\,090$. See [all rows](../checks/results/inverse_error.txt). Equality for arbitrary $j$ is open here.

At time $t$ store the least attainable numerator $F_{j,t}(a)$ for each unit $a=2^t y\bmod3^{j+1}$, using infinity if absent. At zero odd inputs both units modulo three give zero. Every parity list can be lifted to positive starts, and for each list the unit restriction selects two target residues as explained in [the counting proof](CollatzInverseQuantiles.md) §1. For an even final input retain the old entry. For an odd input, from any previous unit $b$ at depth $j-1$, take
$$
          a=3b+2^t\bmod 3^{j+1},\qquad
          F_{j,t+1}(a)\ \le\ 3 F_{j-1,t}(b)+2^t.
$$
Taking minima over these alternatives is exact. Both next parities are available by changing the start by $3\cdot2^t$, which preserves its residue modulo three and changes the state by an odd amount. The first full row gives $w_j$, and once every entry is below $2^t$ no later odd input can improve any entry. This gives $r_j$ and the final maximum.

The remainder of $F$ modulo $3^j$ is given by $a$, so the program stores just the quotient and checks it fits. It compares the first six rows against direct forward iteration and runs through depth 12 in `make check`. Use `make check-inverse-error` for the complete comparison against the saved table. The computation through depth 18 is separate from the Lean proof.
