# Quadratic coverage and polynomial windows in Lean

[Main statements](../formal/Collatz/QuadraticCoverage.lean) · [Finite gaps](../formal/Collatz/QuadraticGaps.lean) · [Plan 013](../plans/013-quadratic-coverage-and-sparse-tests.md)

## 1. A lower bound if there is a counterexample

Write $M_X(D)$ for the fraction of $1\le n\le X$ for which none of $n,\ldots,n+D-1$ ever visits 1 under the ordinary Collatz map. A visit at time zero counts. The last window ends at $X+D-1$.

**Theorem 1.** There are absolute $c,C>0$ with the following property. If a positive integer fails to reach 1, then for some $\rho>0$, for every sufficiently large $X$ and **all** integers $1\le D\le X^c$,
$$
        M_X(D)\ \ge\ \rho \exp\!\left(-C\frac{(\log D)^2}{\log X}\right).
                                                                    \tag{1}
$$
The constants $c,C$ are fixed before specifying the failure. The prefactor and sample cutoff may depend on it. Logs are natural unless indicated otherwise.

**Corollary 2.** For any fixed $0<p\le c$ and $q>Cp^2$, Collatz is equivalent to
$$
  \text{for arbitrarily large }X,\qquad M_X(\lfloor X^p\rfloor)\le X^{-q}.
                                                                    \tag{2}
$$
In particular there is $p_0>0$ for which **any one** fixed $0<p\le p_0$ works with $q=p/100$. A proof of the upper estimate (2) is missing.

Indeed (1) would force the fraction to be at least $\rho X^{-Cp^2}$, exceeding $X^{-q}$ eventually. Under universal convergence the missed fraction is zero. The [real inequalities](../formal/Collatz/QuadraticReal.lean) use $p_0=\min(c,1/(200C))$. The numerical range $p\le0.0000157$ in the [paper estimate](CollatzProgressions.md) uses a different merger proof and a different progression argument. The Lean proof establishes existence of a range with absolute constants.

## 2. A test with no unspecified constants

Take positive integers $m$ and nonnegative odd-input budgets $j$. Set $X=2^{m^3}$ and $D=2^{m^2}$. List the positive integers through $X+D-1$ reaching 1 with at most $j$ odd inputs before that visit. Add $0$ and $X+D$ and sort. With $g$ running over the consecutive gaps put $G(m,j)=\sum_g(g-D)_+$. Then
$$
 \boxed{\displaystyle
   \text{Collatz}\quad\Longleftrightarrow\quad
   \forall a\ge1\ \exists m\ge a,\ j\ge0,\qquad 2^{am} G(m,j)<2^{m^3}.}
                                                                    \tag{3}
$$
All variables in (3) are integers. The [budget algorithm](../formal/Collatz/DecideBudget.lean) makes the comparison finite for any proposed $a,m,j$. The budget is existential. No predetermined upper bound on $j$ is needed.

A [more flexible version](../formal/Collatz/QuadraticGaps.lean) permits $X=2^k$, $D=2^w$, with $k\ge a$, $aw\le k$ and $ak\le w^2$. It suffices to have a finite budget with
$$
      2^{a\lfloor w^2/k\rfloor}\sum_g(g-D)_+<2^k
$$
for every $a\ge1$, each time choosing the sample and width anew. By the [exact gap identity](../formal/Collatz/Gaps.lean) the sum counts missed windows at that budget. Under failure the integer bound in §6 contradicts this for large $a$. The flexible version admits $k=m^3,w=m^2$ whenever $m\ge a$. Conversely, universal convergence gives a finite common budget for each finite sample by taking a maximum.

The [independent computation](../checks/verify_cubic.cpp) compares a sliding minimum with a sum over sorted hits. For $m=3$ there are 134,217,728 anchors and the width is 512. At $a=3$ the strict upper cutoff is 262,144. There are 290,912 misses at $j=51$ and 229,173 at $j=52$. These values only test the finite formulation. [All samples](../checks/results/cubic.txt)

## 3. A binary merger experiment

Let $T$ halve even inputs and send odd $x$ to $(3x+1)/2$. Choose a representative uniformly among $1,\ldots,2^N$. A balanced merger by time $N$ means the $D$ endpoints after $N$ steps agree **and** the $D$ counts of odd inputs agree. Equality of these two coordinates persists under every lift of the binary prefix. The [binary theorem](../formal/Collatz/QuadraticCoverage.lean) with $q=1$ gives absolute positive integers $Q,R$ such that for large $N$, $Qw\le N$ and $D\le2^w$,
$$
        \Pr(\text{merger})\ \ge\ 2^{-R(1+\lfloor w^2/N\rfloor)} .     \tag{4}
$$
This is unconditional. Together with the [upper estimate](../formal/Collatz/BlockTailLower.lean) it places the negative log of the merger probability between positive multiples of $w^2/N$ for $D=2^w$ and $\sqrt N\le w\le N/Q$, increasing $Q$ to at least two.

Represent the current paths as a set $S$ of distinct pairs $(q,x)$ for the affine expressions $x+3^q Z$ on the unrevealed suffix $Z$. A new bit $e$ replaces $x$ by $T(x+3^q e)$ and adds $(x+3^q e)\bmod2$ to the charge $q$. Track the cardinality $l$, the charge span $g$ and the offset measure
$$
          V(S)=\inf_{z\in\mathbb R}\sum_{(q,x)\in S}\sqrt{|x-3^q z|}.
$$
A tie means that distinct pairs have equal charge. The [one-step bound](../formal/Collatz/BlockMass.lean) gives
$\mathbb E[V(S')\mid S]\le(31/32)V(S)+l+1$
by using a center within one of the infimum. A tie with small $V$ therefore gives two nearby endpoints of the same charge.

Fix large $P$ and $128\le b\le P^2$, all integers. First assume $D\le2^{P^2}$. The [preparation estimate](../formal/Collatz/BlockStages.lean) applied with final interval $(b+P)^2$ gives, after $65\cdot128^4\cdot64 P^2+(b+P)^2$ fair bits,
$$
   (b+P)(\mathbb E l-1)\le C_0 P^2,\qquad
                 \mathbb E(g+V)\le C_0 P^2 .
$$
Thus for an absolute integer $H$, with probability at least $1/2$ we have
$$
            U+V\le H P^2,\qquad U=g+4(b+P)l .
$$
Take $P\ge H$, so $U\le P^3$ and $V\le P^{12}$. These two weaker bounds will be preserved at every successful stage.

## 4. A descent trial

Suppose $l\ge2$. At a tie, start a pause as described below. Otherwise the extreme charges are unique. Set $G=\max(g,b)$ and use the interval $(G-b,G+b)$. Until a tie or merger the extreme paths remain extreme, since a difference of charges changes by at most one per step. The [comparison of the extremes](../formal/Collatz/Frontier.lean) allows a flip of the fair bit to match the lower path's parity.

For $i>0$ put $v_i=\nu_2(3^i-1)$ and $W(a,h)=2\sum_{a<i\le h}(v_i+2)$. Allow
$$
                  t=6b(1+W(G-b,G+b))
$$
fair bits. Without interruptions the [pair exit estimate](../formal/Collatz/LocalExit.lean) gives probability at least $1/3$ of exiting through the lower boundary within $t$ steps. Indeed the gap is a martingale until exit. The lower boundary weight starts at least $1/2$, and the penalty for running out of time is at most $bW(G-b,G+b)/t$. This follows from the [Green function](../formal/Collatz/PairGreen.lean) on the actual interval.

Stop also at the first tie or loss of a path. An interruption counts as a successful stop for the comparison, even at the upper boundary. The next action depends on which kind of stop occurred.

* For a lower exit without interruption the span has decreased by $b$. Require $V\le P^{12}$. If $G=b$ a lower exit without interruption is impossible.
* At an interruption allow $V\le P^{20}$. Spend $P$ more fair bits. With probability at least $1/4$ the family has strictly fewer members than at the beginning of the trial and $V\le P^{12}$ again. This [pause estimate](../formal/Collatz/Pause.lean) uses the equal-charge pair bound at polynomial offset and contraction of $V$. In case of a loss already incurred, only the contraction is needed. The same pause works at an initial tie.

The offset conditions cannot simply be imposed after conditioning on the outcome. Here are the details of the [stopped estimate](../formal/Collatz/Trial.lean). For $s$ remaining trial steps put
$$
 B(s,j,S)=(31/32)^j V(S)+s(l+1),
$$
using the original $l$. Start $j=128$ and reduce it by one per step down to zero. On a continuing step the [conditional expectation](../formal/Collatz/TrialReserve.lean) of the new $B$ is at most the old one. An uninterrupted lower exit requires at least $b\ge128$ steps. At such an exit, $V>P^{12}$ costs at least $P^{12}$ in $B$. At any interruption, $V>P^{20}$ also costs at least $P^{12}$ because $(31/32)^{128}\ge1/256$ and $P\ge256$.

We have $l\le P^2$ and $t\le P^6$ by §5. Hence the initial $B$ is at most $P^{12}/12$. Averaging up to the bounded stop loses at most $1/12$ in probability. The acceptable stops have probability at least $1/4$. With the additional pause when needed, one stage succeeds with probability at least $1/16$. The proof averages the continuation probability directly, keeping all unused bits.

## 5. Paying for all the trials

Each successful stage decreases $U$ by at least $b$. At a pause the new span is at most $G+b+P\le g+2b+P$, and at least one member is lost. For elapsed time use the [second bound](../formal/Collatz/TrialBudget.lean)
$$
 \begin{aligned}
    F(g)&=6b\big(g+W(0,g)+W(0,g+b)\big),\\
    T(g,l)&=F(g)+2048b(b+P)l\ \le\ 512b(b+U).
 \end{aligned}
$$
The two overlapping sums ensure $F(G)-F(G-b)\ge t$. Thus a full trial is covered when the span decreases by $b$. To bound an interrupted stage, use the elementary valuation sums
$$
    W(0,g)\le9g,\qquad
    W(g,g+h)\le9h+1+2\lfloor\log_2(g+h)\rfloor
$$
for positive $g+h$. They follow by counting multiples of powers of two. In particular
$$
 F(g+h)-F(g)\le114b(h+1+\lfloor\log_2(g+h+b)\rfloor).
$$
For $g\le P^3$, both the price $t$ and the possible increase $F(g+2b+P)-F(g)$ are at most $684b(b+P)$. This gives $t\le P^6$. The reduction in $l$ covers both charges and the $P$-bit pause. Charging the local sum of valuations avoids paying a logarithmic surcharge for every uninterrupted descent.

From $U+V\le HP^2$ the [trial induction](../formal/Collatz/RepeatedTrials.lean) therefore allows $H(1+\lfloor P^2/b\rfloor)$ stages and at most $512b(b+HP^2)$ bits. Including the preparation gives an [absolute integer $C_1$](../formal/Collatz/QuadraticMerger.lean) such that $C_1 bP^2$ bits suffice for a success probability at least $2^{-C_1(1+\lfloor P^2/b\rfloor)}$.

For an available prefix of $\lfloor k/q\rfloor$ bits with fixed integer $q\ge1$, take
$$
  s=\max(w,\lfloor\sqrt{k}\rfloor+1),\qquad P=\lfloor\sqrt s\rfloor+1,\qquad
  b=\left\lfloor\frac{k}{q C_1 P^2}\right\rfloor .
$$
For large $k$ and $512q C_1w\le k$, the [integer schedule](../formal/Collatz/QuadraticSchedule.lean) gives $128\le b\le P^2$, $w\le P^2$ and $1+\lfloor P^2/b\rfloor\ll_q 1+\lfloor w^2/k\rfloor$. This proves (4) and the corresponding bound with time $\lfloor k/q\rfloor$.

## 6. From binary classes to missed windows

If there is a counterexample, the [checked density input](../formal/Collatz/Density.lean) gives a positive integer $d$ such that $Y\le d\cdot\#\{\text{failures through }Y\}$ for large $Y$. Fix $q=100^{20}+1$ independently of $d$. Take $k=\lfloor\log_2 X\rfloor$, $N=\lfloor k/q\rfloor$ and $L=\lfloor X/2^N\rfloor$.

The [absolute prefix theorem](../formal/Collatz/AbsolutePrefix.lean) gives at least $L/(8d)$ failures among $r+2^N i$, $0\le i<L$, for **every** $1\le r\le2^N$ once $X$ is large enough. Indeed after $N$ steps each class maps to a progression of stride $3^g$ with $g\le N$. Use the largest multiple of $2^{100^{20}N}$ not exceeding $L$, so at least half the length remains. The [ternary digit comparison](../formal/Collatz/DigitTransfer.lean) against a consecutive average has error $O(1/N)$ uniformly. The average is at least $1/(2d)$ on this scale, and the error is eventually at most $1/(4d)$. For the last representative use residue zero, omitting zero itself.

If a class gives a balanced merger, each failing anchor in it gives an entirely failing block. Thus we can [sum the lower bound](../formal/Collatz/QuadraticTransfer.lean) over just the merging classes, however sparse they are. Since $X\le2\cdot2^N L$, for absolute $Q,R$ and $Qw\le k$ this gives
$$
         M_X(2^w)\ \ge\ \frac1{16d}\,2^{-R(1+\lfloor w^2/k\rfloor)} .
$$
For $D>1$ round up to the next power of two, $w\le2\log_2 D$. Using $k\ge(\log_2 X)/2$ gives (1) with $c=1/(4Q)$, $C=8R$ and $\rho=1/(16d\,2^R)$. For $D=1$ use $w=0$.

The [independent arithmetic checks](../checks/verify_quadratic.py) exercise local exit prices, both kinds of interruptions, lower and upper exits and the lift to positive representatives. [Output](../checks/results/quadratic.txt) · [Audit of statements and axioms](../formal/Audit.lean)
