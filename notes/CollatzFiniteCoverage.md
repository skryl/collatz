# A finite deadline for the coverage test

[Lean proof](../formal/Collatz/Deadline.lean) · [Windows](../formal/Collatz/DeadlineWindows.lean) · [Executable test](../formal/Collatz/DeadlineCheck.lean) · [Verification](../formal/Audit.lean)

The [Gaussian first-visit theorem](CollatzGaussianClocks.md) also verifies the test below with 7.23 ordinary steps per bit, rounded down. The argument here gives a uniform power saving for descent to a variable barrier.

## 1. The integer test

Write $C$ for the ordinary Collatz map, $T$ for its shortcut and $x=1+\lfloor\log_2 X\rfloor$ for the bit length of $X\ge1$. Set
$$
 D=2^{\lfloor\sqrt{x-1}\rfloor},\qquad k=209x.
$$
For every $1\le n\le X$ test whether some $n+i$, $0\le i<D$, reaches 1 at an ordinary time in $[0,k]$. Include all those offsets even when $n+i>X$. Count an anchor once if every test fails. Write $U(X)$ for the number of such anchors.

**Theorem.** Each of the following conditions is equivalent to the Collatz conjecture.

* For every pair of positive integers $d,N$ there exists $X\ge N$ with $dU(X)<X$.
* $U(X)/X\to0$.

The first condition suffices even with unlimited time. Indeed,
$$
 \lfloor\sqrt{\lfloor\log_2 X\rfloor}\rfloor\log 2
 \le\sqrt{\log X}
$$
by squaring, since $\log 2\le1$. A miss with unlimited time at the larger width $\lfloor\exp(\sqrt{\log X})\rfloor$ implies a miss in the test. Apply the [critical coverage equivalence](CollatzFormalReduction.md). The converse will use just the first member of the window.

Both the width and the count use only integer operations. The open part is to control the count for unbounded samples. The existence of one successful sample for a given tolerance does not establish either condition.

## 2. The reserve after descent

Let $q$ denote the number of odd inputs in the first $i$ shortcut steps. Then
$$
 C^{i+q} n=T^i n,\qquad 3^q n\le 2^i T^i n.
$$
If $0<T^i n\le n$, then $2^{19q}\le3^{12q}\le2^{12i}$. Consequently, if $n>0$ hits $[1,B]$ by shortcut time $128x$, it hits that interval by ordinary time $\lfloor3968x/19\rfloor$. Take time zero when $n\le B$. The [uniform descent proof](CollatzUniformPassage.md) now gives
$$
 \#\{1\le n\le X:C^j n>B\text{ for all }19j\le3968x\}
 \le K_\eta X B^{-\eta}
$$
for every $B,X\ge1$ and every $\eta>0$ with $0.9659067\cdot 2^\eta<1$, including [the improved exponent](CollatzAdaptiveDescent.md) $\eta=0.050044$.

Fix $Z$ and hold $B$ fixed for now. Among $m\le B$ and $z\le Z$ for which $m$ ever visits $z$, take the maximum $H$ of the first ordinary visiting times, with zero adjoined. This is finite. No assumption is made about whether the other pairs have a visit.

For large enough $X$ we have $209x-3968x/19=3x/19\ge H$. Every start entering the barrier by the previous deadline therefore visits by $209x$ **all** targets through $Z$ which it ever visits. For each fixed $B$ the upper limiting exceptional fraction is at most $K_\eta B^{-\eta}$. Let $B\to\infty$. The finite maximum gives no effective uniform starting point for this limit.

## 3. Transfer to windows

The argument proves the same limiting density for finite and eventual visits to any fixed target by the [natural density theorem](CollatzNaturalDensity.md). Let $h$ be the visiting density of 1. Write $M_X(D)$ for the unlimited miss fraction, $M_X^{[k]}(D)$ for the fraction missed by time $k$ and $L_X(k)$ for the fraction of anchors that reach 1 strictly after $k$ for the first time. Then
$$
 M_X(D)\le M_X^{[k]}(D)\le M_X(1)+L_X(k) \qquad (D\ge1).
$$
The second inequality tests just the anchor. Thus for any choice $k=k(X)$ with $L_X(k)\to0$, the finite miss fraction tends to $1-h$ whenever $\log D=o(\sqrt{\log X})$. If Collatz holds, the upper bound tends to zero at **every** width, proving the converse in §1. The same proof works at each fixed critical multiplier for the equivalence. This squeeze alone gives no precise finite-time profile at critical widths when $h<1$.

## 4. Checks

Lean identifies `scan` with the cardinality of the failed-anchor set and checks the examples $U(64)=0$ and `scan 20 4 64 = 1` by kernel reduction. The [independent checker](../checks/verify_deadlines.py) compares over 4.5 million shortcut prefixes with ordinary iterates and 13,824 counts with the [sorted gap formula](../formal/Collatz/Gaps.lean). The [output](../checks/results/deadlines.txt) includes an additional column for eight steps per bit.
