# Counting late first passages in Lean

For the shortcut map $T$, a single step sends $n$ to $n/2$ if it is even and to $(3n+1)/2$ if it is odd. Let $\tau_R(n)$ be the first time $i\ge0$ with $T^i n\le 2^R$, and put $\tau_R(n)=\infty$ if there is no such time.

**Finite bound.** For integers $x,R\ge0$, let $\rho=969/1000$. The Lean theorem [missed_card](../formal/Collatz/DescentBound.lean) gives
$$
  2^{-x}\#\{1\le n\le2^x:\tau_R(n)>128x\}
       \le 2112(128x+1)(R+33)\rho^R.                         \tag{1}
$$
For $8\le R\le x$ and any finite set $A$, include also those starts whose first landing is in $A$. The [extra term](../formal/Collatz/DescentLanding.lean) on the right is at most
$$
         32(128x+1)(R+1)|A|\,2^{-R}.                        \tag{2}
$$
In particular, take $A$ to be all failures of Collatz through $2^R$. Every failure through $2^x$ belongs to this enlarged exceptional set. The same implication works for any property preserved by a forward step.

At a fixed threshold the bound grows with $x$. The [uniform passage theorem](CollatzUniformPassage.md) removes this loss. Even a small exceptional fraction could contain a counterexample. These estimates quantify descent to an intermediate level.

## 1. A single crossing

Choose an octave $2^{r-1}<n\le2^r$. A stage starts at a value $v\le2^q$, initially $q=r$ and $v=n$. When $q>R$, set
$$
        q'=\lfloor127q/128\rfloor,\qquad p=\max(R,q').
$$
Take up to $q$ steps looking for the first value at most $2^p$, including the stage start. On success continue at rank $p$ unless it is the final rank. The cost inequality $q+128q'\le128q$ gives a total budget $128r$, including a possible final stage or failure. The final stage need only fit in its own allowance $q$.

Failure forces $T^q v>2^{q'}$. We count all $v$ with that endpoint, regardless of earlier crossings. If $s$ inputs are odd, [the affine upper bound](../formal/Collatz/TracePacking.lean) gives
$$
   2^q T^q v\le 3^s(v+2^q),\qquad 2^{q'}\le 2\cdot 3^s.
$$
Use $a=97/56$ and $b=141/100$. Since $a^2\ge3$ and $b^{256}\le 2^{127}$, the last comparison gives $b^{2q}\le2^{q'+1}\le4a^{2s}$. On the full period $1,\ldots,2^q$ the sum of $a^s$ is $(1+a)^q$ by the parity bijection. The [number of adverse endpoints](../formal/Collatz/DescentParity.lean) is therefore at most
$$
                  2((1+a)/b)^q\le 2\cdot 2^q \rho^q.
$$

## 2. Recovering the starts

At elapsed time $t$ with $s$ odd inputs and current value $v$ define $Y=2^t v$, $Z=3^s n$. Maintain
$$
                  0\le Y-Z\le4(q+1)2^{-q}Y.                \tag{3}
$$
This holds initially with zero error. For a crossing to rank $p<q$, the previous error in units of $2^{-p}$ is at most $2(q+1)$. At each step with current value $y>2^p$, set $e=y\bmod2$. The new pair is $(3^eY+2^t e,3^e Z)$, and the added term $2^t e$ is at most $2^{-p}$ times the new first coordinate. This costs at most one more unit. For $q\ge8$ the new error uses at most $2(q+1)+q\le4(p+1)$ units, proving [transport through the first crossing](../formal/Collatz/DescentTransport.lean).

Fix $q,t,v$ and the source octave. When $q\ge8$, (3) gives $3Y/4\le Z\le Y$. If two admissible sources $n,m$ had odd counts $s>u$, then $3\cdot3^u n\le Y\le4\cdot3^u m/3$, hence $9n\le4m$, impossible in the octave. Thus $s$ is common. Now $Y/3^s\le2\cdot2^r$, so (3) puts all the sources in an interval of length $8(q+1)2^{r-q}$. Including endpoints the [count](../formal/Collatz/DescentFiber.lean) is at most $16(q+1)2^{r-q}$.

## 3. Adding the counts

At a failed stage there are at most $128r+1$ possible times and $2\cdot2^q\rho^q$ values of $v$. Multiply by the source count and sum over $q$. The [geometric sum](../formal/Collatz/DescentSum.lean) satisfies
$$
   \sum_{q=R}^r(q+1)\rho^q\le 33(R+33)\rho^R .
$$
Summing the factors $2^r$ over octaves costs at most $2\cdot2^x$. This yields (1) when $R\ge8$, with $2112=2\cdot32\cdot33$. Below rank eight the bound follows from the sample size alone.

If no stage failed, the last crossing is exactly the first hit of $[1,2^R]$. Use the same source count with $q=R$ and at most $|A|$ landing choices. Including the initial values at most $2^R$ gives (2). More precisely, in the induction from $x$ to $x+1$, the new octave costs $16(128(x+1)+1)(R+1)|A|\,2^{x+1-R}$. This leaves room for all the smaller octaves in the coefficient 32.

## 4. A consequence for the ordinary clock

For an arbitrary integer $X\ge2$, write $u=\lfloor\log_2 X\rfloor$ and $j=\lfloor\log_2 u\rfloor$. Among $1,\ldots,X$, the fraction with no ordinary iterate at most $u^{23}$ by time $256(u+1)$ is at most
$$
                          2\cdot10^9 (99/100)^j .
$$
Indeed, use $(x,R)=(u+1,23j)$ in (1), $2^{u+1}\le2X$, $2^{23j}\le u^{23}$, and $2\rho^{23}\le97/100$. The factor $j+1$ is absorbed by $(j+1)(97/100)^j\le50(99/100)^j$. Each shortcut step takes at most two ordinary steps. [Lean proves](../formal/Collatz/DescentDensity.lean) that for every positive integer $d$ the exceptional count multiplied by $d$ is strictly below $X$ for all sufficiently large $X$.

## Comparison and checks

The first-passage method follows [Idris Ali Shaik, §§3–4](https://doi.org/10.5281/zenodo.22525724). His sharper theorem gives an exponent about $9.99111334$ with an arbitrarily slowly diverging multiplier, plus time and height estimates. [Hiroyuki Nashida, Theorem A](https://doi.org/10.5281/zenodo.22986671) gives a related octave bound for infinite avoidance. His Theorem 1.1 removes the sample-size loss using a deeper recursion. Here the finite deadline, first-landing term and all constants in (1)–(3) are proved directly in the local project.

Use `make check-lean` for the theorem statements and axiom audit. The [enumeration check](../checks/verify_descent.py) exercises the crossing rules separately. [Recorded results](../checks/results/descent.txt) · [Plan 005](../plans/005-finite-descent-and-transport.md)
