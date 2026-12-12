# A finite coverage test on normalized powers of three

[Plan 033](../plans/033-inverse-errors-and-rotation-tests.md) · [Inverse errors](CollatzInverseError.md) · [Joint law on paper](CollatzPowerList.md) · [Lean statement](../formal/Collatz/PowerFinite.lean)

For a fixed nonnegative integer $A$ we give a test equivalent to the full Collatz conjecture. A single test at rank $L$ involves only integer operations and at most $1+A\lfloor\sqrt L\rfloor$ orbits per anchor. The open part is a bound on how many anchors it misses at arbitrarily high ranks.

## 1. Statement

Let $C$ be the ordinary map, $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. For $1\le b\le2^L$ and $0\le j\le A\lfloor\sqrt L\rfloor$ form
$$
 p_j=\lfloor\log_2(3^j)\rfloor,\qquad q_j(b)=\left\lfloor\frac{4b\,3^j}{2^{p_j}}\right\rfloor,
 \qquad
 y_j(b)=q_j(b)+
 \begin{cases}
  3& q_j(b)\equiv1\pmod3,\\
  2& \text{otherwise}.
 \end{cases}
$$
The ratio $3^j/2^{p_j}$ is between one and two. Its logarithm to base two advances by $\log_2 3$ modulo one. The adjustment makes $y_j(b)$ a unit modulo three.

Charge one miss to $b$ if **none** of these starts visits 1 by ordinary step
$$
                      k_L=\left\lfloor\frac{723(L+5)}{100}\right\rfloor .
$$
Count step zero and the deadline itself. Write $F_A(L)$ for the number of misses.

**Theorem.** For every fixed $A\ge0$, the following are equivalent.

1. Every positive integer reaches 1.
2. $F_A(L)/2^L\to0$.
3. For every pair of nonnegative integers $d,N$, some $L\ge N$ gives $dF_A(L)<2^L$.

In fact at each rank one may use any predetermined nonempty list $S_L$ of indices in the given range. A singleton works, including the sequence $j=A\lfloor\sqrt L\rfloor$. Different ranks need no compatibility. A deadline miss does not imply a divergent orbit.

## 2. Putting the preimages inside one block

Let $T$ denote the shortcut map which also divides by two at each odd step. For $T^t x=y$ with $j$ odd inputs put $e=2^t y-3^j x$. The [inverse bound](CollatzInverseError.md) supplies a unit start for every unit $y$ and every $t\ge r_j$ with $0\le e<2^{r_j}$. We use $r_j\le4j$. Indeed for the allowance $f_0=0$, $f_{j+1}=3f_j+2^{w_j}$ with worst time $w_j\le4j$, induction gives $8f_j<2^{4j}$. Apply the [remainder estimate](../formal/Collatz/ForcedRemainder.lean).

Choose $w\ge0$ and $D=4\cdot2^w$. If $t=w+p_j\ge r_j$, then $y_j(b)$ has such a preimage in $(bD,(b+1)D]$. To see this, the floor and the two possible increments give
$$
             4b\,3^j+2^{p_j}\le 2^{p_j}y_j(b)\le4(b+1)3^j.
$$
Multiply by $2^w$. Subtracting $e<2^{r_j}\le2^t$ leaves a value strictly above $3^j bD$ and at most $3^j(b+1)D$. Divide by $3^j$. Thus failure of every start in the block forces failure of every admissible probe. This implication uses eventual failure, which is invariant under $T$.

## 3. Transferring a count

For $1\le n\le MD$ set $b=1+\lfloor(n-1)/D\rfloor$. Then $1\le b\le M$ and every integer of $(bD,(b+1)D]$ lies in $[n,n+2D)$. The pair $(b,(n-1)\bmod D)$ determines $n$. Thus if all $j$ in a list $S$ satisfy $w+p_j\ge r_j$,
$$
 \#\{n\le MD:[n,n+2D)\text{ contains no success}\}
 \ \le D\,\#\{b\le M:\text{all probes in }S\text{ fail}\}.        \tag{1}
$$
Here and below anchors are positive and windows may extend beyond the sample.

Take $M=2^L$, $w=4A\lfloor\sqrt L\rfloor$, $X=MD$, $S=S_L$. With $L\ge1$,
$$
 2D=2^{4A\lfloor\sqrt L\rfloor+3}
           \le\left\lfloor\exp((4A+3)\sqrt{\ln X})\right\rfloor .
$$
Indeed $\ln X\ge L\ln 2$ and $\ln 2<1$. The [formal proof](../formal/Collatz/PowerTransfer.lean) uses the corresponding integer width bound. Enlarging a window decreases the miss count. The last count in (1) is at most the deadline miss count. Condition 3 therefore supplies arbitrarily small missed fractions at arbitrarily large $X$ for one fixed critical width coefficient. The [critical coverage theorem](CollatzFormalReduction.md) proves condition 1.

Conversely assume condition 1 and pick any one index of $S_L$. As $b$ increases by one, the floor increases by at least four and the adjustment can decrease by at most one. Thus $b\mapsto y_j(b)$ is injective, with $4b+2\le y_j(b)\le8b+3\le16M$. The number of missed anchors is bounded by the number of starts through $16M$ that have yet to reach 1 by $k_L$. Since $16M$ has $L+5$ bits, [the ordinary clock bound](CollatzGaussianClocks.md) makes the latter count $o(16M)=o(M)$. This proves condition 2, which implies condition 3.

The Lean proof uses only [the integer geometry](../formal/Collatz/PowerUnit.lean), [the transfer](../formal/Collatz/PowerTransfer.lean), [the finite count](../formal/Collatz/PowerFinite.lean) and their formal dependencies. The [marked limit law](CollatzPowerList.md) additionally describes correlations among probes and the effect of prescribing low bits. That paper argument is independent of the proof of the equivalence above.

## 4. Reproducing finite checks

Run `python3 checks/verify_power_list.py` from the repository root. The [script](../checks/verify_power_list.py) uses the [separate inverse table](../checks/results/inverse_error.txt) through $j=18$. Taking $w=\max_{j\le18}(r_j-p_j)=13$, direct forward iteration finds all 152 prescribed preimages for $1\le b\le8$, $0\le j\le18$ in the blocks of width $32768$. It checks the time, odd count, unit condition and error simultaneously.

Here are [selected miss counts](../checks/results/power_list.txt). Each column uses the full list for its $A$.

| $L$ | Anchors | Steps | $A=0$ | $A=1$ | $A=2$ | $A=4$ |
| --- | --- | --- | --- | --- | --- | --- |
| 6 | 64 | 79 | 23 | 5 | 0 | 0 |
| 10 | 1024 | 108 | 312 | 46 | 17 | 1 |
| 14 | 16384 | 137 | 4836 | 1041 | 401 | 79 |
| 18 | 262144 | 166 | 77897 | 15333 | 4648 | 687 |

The Lean kernel also computes $F_1(6)=5$. At $L=18$ the four list lengths are $1,5,9,17$. These finite differences leave all three equivalent conditions open.
