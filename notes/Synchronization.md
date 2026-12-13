# Synchronizing a block in a prescribed interval

Write $T$ for the **ordinary** map. Fix $L,r\ge 0$, $m,d\ge1$. There exist positive integers $K,C$ such that for **every** $z$ with $3\nmid z$ and **every** $X\ge Kz$, some $y=r+mk$ and $t$ satisfy

$$
 X<y,\qquad d(y+L)\le(d+1)X,\qquad 2^t z\le Cy,
 \qquad T^t(y+i)=z\quad(0\le i\le L).
$$

This is [`located_block`](../Collatz/Windows.lean). It places the whole block of $L+1$ consecutive starts inside the interval. The start and time may depend on $X$ and $z$. The constants do not. Since $y\le2^t z$ by [`steps_bound`](../Collatz/Coverage.lean), this gives a common time between $\log_2(y/z)$ and $\log_2(y/z)+\log_2 C$. It does not require $t$ to be a first visit. The constants are existential and can depend very badly on $L,m,r,d$.

For example, taking $L=9$, $r=3$, $m=10$, $d=100$ and $z=1$ gives a run of ten consecutive starts, beginning with a number ending in 3, all at 1 at a common time in every sufficiently large interval $(X,1.01X]$. To place a block in an arbitrary component, first use [`component_mod`](../Collatz/Coverage.lean) to choose a target in that component congruent to 1 modulo 3.

## How to obtain a common time

### Equal slopes

Consider a pair $x+mk,x+mk+g$ with odd $m$. Restrict $k$ to a subprogression so that the first form has chosen low binary digits. If $g$ is positive and even, make the two forms even and halve them together.

For odd $g$, write $3g+1=2^{j+1}(2v+1)$. Choose the first form to be $2^{j+1}(2u+1)$ with $u$ varying on an odd-stride progression. The second form is odd. After $j+3$ ordinary steps the two images are

$$
 3u+2,\qquad 3u+2+v.
$$

Indeed the first form takes $j+1$ halvings, an odd step and one halving. The second form takes an odd step and $j+2$ halvings. Since $4v+2\le3g+1$, the gap strictly decreases. Induction constructs a merger on an entire subprogression, without testing individual starts.

### Different slopes and prior clocks

If the slopes are $m$ and $3^h m$, $h>0$, and the intercepts $x,y$ satisfy $3^h x\ne y$, the exact power of two dividing their discrepancy determines a common halving prefix. Choose low bits so that the smaller slope then has odd input and the larger slope has even input. One odd rule on the first side and a halving on each side reduce the exponent gap by one. If $3^h x=y$, first arrange two odd inputs. The two affine increments then break the proportionality. [Pairs](../Collatz/Pairs.lean) treats this exceptional case and removes factors of two in the initial stride.

The final classification in [Slopes](../Collatz/Slopes.lean) uses two prior clock readings $a,b$. For starts $x+mk,y+nk$ with $m,n>0$, a fixed pair of remaining times $i,j$ with $a+i=b+j$ gives a common value throughout some infinite subprogression if and only if

$$
 6^u 2^a m = 6^v 2^b n \quad\text{for some }u,v\ge0.
$$

For necessity use [`steps_six`](../Collatz/Affine.lean). On a residue class modulo $2^t$, the image of $x+2^t k$ after $t$ steps is $T^t(x)+6^c k$ for some $c\le t$. Comparing slopes forces the stated equality. For sufficiency take $b$ steps on the first form and $a$ on the second after restricting the parameter to multiples of $2^{a+b}$. The remaining slopes have ratio an integral power of six. Removing the forced binary prefix from that power leaves exactly the power of three and the clock difference handled above.

In particular, synchronization at equal times requires $m/n=6^j$ for some integer $j$. With an incompatible ratio at most $2^t$ indices in the **entire** half-line can have synchronized by common time $t$, since two in the same class modulo $2^t$ would force compatibility. See [`incompatible_count`](../Collatz/Multiplicity.lean). This bound concerns equal times. It says nothing against meeting at different times.

### Finite families

To synchronize finitely many forms, successively merge each with the reference form on a finer progression. Earlier equalities persist at later times. A last binary refinement makes the common endpoint affine with positive slope. [`family_iff`](../Collatz/Families.lean) classifies such families. [`family_supply_iff`](../Collatz/Windows.lean) proves precisely the same classification for a prescribed relative interval on the reference form with bounded clock overhead.

## How to place the common endpoint

1. **Choose a fine ratio.** For an odd modulus $q$, let $p$ be a positive period of 2 modulo $q$. By putting normalized powers of $3^p$ into finitely many bins, and remembering the binary exponent modulo $p$, [PowerGrid](../Collatz/PowerGrid.lean) finds $1<2^A/3^D\le1+1/d$ with $p\mid A-D$. If the first close ratio lies on the wrong side of one, take its powers until they cross $2^p$ and use the preceding power.
2. **Use the class $-1$.** Choose a seed $x$ that reaches $z$ in a bounded number of steps and has $q3^{DT}\mid x+1$ for a sufficiently large fixed $T$. This uses [`uniform_progression`](../Collatz/Coverage.lean). The inverse rule $w\mapsto 2(w+1)/3-1$ can be applied $Di$ times for $0\le i\le T$. Call the result $w_i$.
3. **Cross the requested location.** Choose $n$ divisible by $p$ with $2^nx\le X<2^{n+p}x$. Put $y_i=2^{n+(A-D)i} w_i$. All $y_i$ are $-1$ modulo $q$. Exactly
   $$(3^D)^i(y_i+2^{n+(A-D)i})=(2^A)^i2^n(x+1).$$
   Hence $3^D y_{i+1}\le 2^A y_i$. For $T$ with $(2^A/3^D)^T>2\cdot 2^p$, positivity of $w_T$ gives $y_T>X$. The first crossing lands in the requested interval. No monotonicity assumption is needed. Only the $n$ doublings have unbounded cost. See [Placement](../Collatz/Placement.lean).
4. **Transfer through affine maps.** [Supply](../Collatz/Supply.lean) shows how to change the progression used for measuring location, narrowing the input window and accounting for rounding and intercepts. A fixed inverse prefix moves the special residue into any chosen progression. Applying this transfer again to the synchronized family gives the theorem.

## What this implies for a cut

A proper invariant label takes both values on arbitrarily long consecutive runs even after sampling on $r+mk$. Each value also occurs in every sufficiently large interval of fixed relative width. These two facts rule out a finite state machine reading the base-$b$ digits of $k$ for any $b\ge2$.

Take a bounded collection of positive prefix representatives for every reachable state. For sufficiently large suffix length $t$, each of these prefixes has a suffix giving label zero, by the interval result. But a sufficiently long run of ones contains an entire aligned block of $b^t$ indices, hence a prefix for which every such suffix gives one. Equal states would give identical answers on identical suffixes. This also rules out finite initial errors. The argument is [`automatic_rigidity`](../Collatz/Automata.lean).

Proving that the label “eventually reaches 1” actually has such a recognizer is open. The interval theorem controls fixed widths relative to the location. It gives no fixed absolute bound on the gaps between visitors to 1.
