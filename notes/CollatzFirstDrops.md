# Verified first drops and twelve odd inputs

[Plan 023](../plans/023-kernel-checked-first-drops.md) · [Lean proof](../formal/Collatz/DropTransfer.lean) · [Independent check](../checks/verify_drop.py) · [Output](../checks/results/drop.txt)

**Every positive start through $16\,777\,217$ reaches 1.** Lean checks the arithmetic tables and every class of starting values. The goal is a reusable formal bound. The [separate C++ calculation](CollatzSimpleCorrection.md) and [larger published computations](https://pcbarina.fit.vutbr.cz/) cover longer intervals.

Two consequences in Lean are runs of $1\,505\,389$ clean relative counts at ternary cuts and minimum shortcut and ordinary periods $21\,565$ and $35\,171$ for a second positive cycle. The period calculation uses a further restriction on the heights of twelve successive odd inputs.

## 1. The finite check

Write $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Write $Q_k(n)$ for the number of odd inputs before time $k$. For $2\le n<2+2^{24}$ the [checker](../formal/Collatz/DropVerify.lean) and [transfer proof](../formal/Collatz/DropTransfer.lean) give the alternative
$$
        n\equiv 2\bmod 3\quad\text{or}\quad \exists i,\quad T^i n<n.
$$
In the first case $2\lfloor n/3\rfloor+1$ is a smaller positive predecessor. In the second case the forward image is positive. Strong induction from 1 proves convergence and hence a strict drop for every checked start above 1.

A node represents inputs $x+aj$ with current values $y+bj$ for $0\le j<2^k$. The inequalities $y<x$ and $b\le a$ settle the whole node. Otherwise split $j=2m+\epsilon$. Take $x'=x+a\epsilon$, $a'=2a$, $v=y+b\epsilon$, $y'=T(v)$ and $b'=3^{v\bmod 2}b$. These update rules follow from $T(v+2bm)=T(v)+3^{v\bmod2}bm$.

Start with the 256 representatives $2\le x<258$. A preliminary test with $a=b=1$ and $y=x$ follows each representative for up to eight steps, checking the inequalities along the way. At step $i\le8$ the progression has stride $2^i$, so a pass covers the required class of stride 256. The main tree starts at time eight with $a=256$, $y=T^8x$, $b=3^{Q_8(x)}$, $k=16$. At a leaf test the congruence or look for a strict drop by repeated eight-step jumps. Two packed natural numbers with 256 digits each in radix $8192$ give the jumps by the [lifting identity](../formal/Collatz/Parity.lean)
$$
    T^8(256j+r)=T^8r+3^{Q_8(r)}j,\qquad 0\le r<256 .
$$
The digits are checked against both terms at every $r$ by kernel reduction. The tree itself is evaluated with `decide +kernel` after splitting off the initial eight bits. The theorem requires no external calculation.

The Python comparison independently rebuilds both tables. It then checks all starts individually, using eight-step jumps above 2 and a single step at 2. The jump count up to the first sampled drop is at most 39, first attained by $8\,865\,705$. Sampling every eight steps can miss an earlier drop.

## 2. Runs of clean relative counts

In the [clean-run bound](CollatzCleanRuns.md) take $M=2^{24}+2$. For $3^A=o(U)$ the upper density of distinct exceptional pairs per relative count is at most $\rho_M=3495/5261335996$. At $L=1\,505\,389$ the lower density of clean run starts is at least $1-L\rho_M=1441/5261335996>1/3\,700\,000$. [Lean](../formal/Collatz/CutTailChecked.lean) verifies this strict lower bound and the existence of these runs arbitrarily far out through every fixed depth. The condition for all $L$ remains open.

\newpage

## 3. A cycle cannot spend all its odd steps near the minimum

Let $M=2^{24}$ and $B=22\,400\,000$. Every input of a second positive cycle exceeds $M$. The next argument works on any finite shortcut path whose inputs are at least $M$.

**Block inequality.** If $Q_t(n)=12$, then
$$
             2^t B^{12}T^t n\le(3B+1)^{12} n.                     \tag{1}
$$
Replacing $B$ by $M$ follows from the pointwise bound at each odd step. The larger $B$ in (1) comes from comparing every odd input with the least odd input of the block.

Write $x_i$ for these odd inputs in order, $0\le i<12$, and take $r$ minimizing $x_r$. For $i<j$, let $h=j-i$ and let $s$ be the number of shortcut steps between $x_i$ and $x_j$. Then
$$
       3^h x_i\le 2^s x_j\le (3+1/M)^h x_i.
$$
Put $P_h=2^{\lfloor\log_2 3^h\rfloor}$. For $0\le h<12$ we have
$P_h\le3^h\le(3+1/M)^h<2P_h$, with the first inequality strict for $h>0$.

* For $i\ge r$, put $h=i-r$. Since $x_i\ge x_r$, the intervening $2^s$ is at most $P_h$. Hence $M/x_i\le P_h/3^h$.
* For $i<r$, put $h=r-i$. Now $2^s\ge 3^h>P_h$, so $2^s\ge 2P_h$. Hence $M/x_i\le (3+1/M)^h/(2P_h)$.

With $K=10^4$, multiply these bounds by $K$ and round up to integers $w_{r,i}$. [Lean](../formal/Collatz/DropTwelve.lean) checks the twelve integer comparisons
$$
       B^{12}\prod_{i=0}^{11}(3MK+w_{r,i})
                    \le (3B+1)^{12}(MK)^{12} .
$$
The largest product occurs at $r=11$. Multiplying $3+1/x_i\le 3+w_{r,i}/(MK)$ at the odd inputs and accounting for all halvings gives (1).

## 4. The period lower bounds

Let $d$ be a shortcut period with $m$ odd inputs. Take twelve laps and split them into $m$ successive blocks with twelve odd inputs apiece, including any trailing even steps in the final block. Multiplying (1), cancelling the identical starting and ending state and taking twelfth roots yields
$$
                      3^m\le 2^d\le(3+1/B)^m .
$$
The first inequality follows directly from the homogeneous part of the iteration. The [period proof](../formal/Collatz/DropPeriod.lean) checks both power comparisons
$$
       (3B+1)^{12941}<2^{20511}B^{12941},\qquad 2^{1054}<3^{665}.
$$
Therefore
$$
             \frac{12941}{20511}<\frac m d<\frac{665}{1054}.
$$
The outer fractions have determinant one. Writing $(m,d)$ in the basis of their numerator-denominator pairs gives two positive integer coefficients. Thus $m\ge13\,606$ and $d\ge21\,565$. For the minimum shortcut period the ordinary period is [exactly](../formal/Collatz/PhasePeriods.lean) $e=d+m\ge35\,171$. In particular $de\ge758\,462\,615$.

## 5. Consequences for endpoint comparisons

Write $h$ for the density of convergence. Let $S,O$ be the limiting shortcut and ordinary agreement probabilities for two independent starts at late deadlines. Write $L$ for the probability of agreement on both maps in that limit. The [component law](CollatzTimedPairs.md) assigns a periodic component of mass $p$ contributions $p^2/d,p^2/e,p^2/(de)$ respectively. The main cycle has $d=2,e=3$. The [sharper phase estimates](../formal/Collatz/DropPhase.lean) give
$$
 \frac{5371}{33452}(S-h^2/2)\le2S-3O
              \le\frac{92}{573}(S-h^2/2),
 \qquad
 0\le6L-h^2\le\frac6{758462615}\sum_{\text{other cycles}}p^2 .
$$
For the [three-endpoint test](CollatzSingleClock.md) on one start, the limiting fraction of misses lies between $(35168/35171)(1-h)$ and $1-h$. These bounds give no upper limit on a possible cycle length or on an escaping trajectory.
