# Comparing unordered edges at the same time

Let $T$ be the ordinary map and $E_x=\{x,T(x),T^2(x)\}$. Advance an edge by $E_x\mapsto E_{T(x)}$. This is [well-defined](../Collatz/Folded.lean), since the only ambiguous edge is $\{1,2,4\}$ and all three of its indices give it back. Equal edges stay equal.

Count **positive even** starts $n<X$ in two ways.

* $B(X)$ counts $n$ for which $T^t(n)\ne T^t(n+1)$ for every $t\ge0$.
* $F(X)$ counts $n$ for which $E_{T^t(n)}\ne E_{T^t(n+1)}$ for every $t\ge0$.

[ComponentDensity](../density/ComponentDensity.lean) proves for every real $s$

$$
\begin{aligned}
 B(X)=O(X/(\log_2 X)^s)&\quad\Longleftrightarrow\quad s\le1/2,\\
 F(X)=O(X/(\log_2 X)^s)&\quad\Longleftrightarrow\quad s\le1/2\ \text{or Collatz holds}.
\end{aligned}
$$

Waiting as long as desired cannot improve the exponent for $B$. For $F$, proving an improvement of any fixed positive size would finish the connectivity proof. **This improvement remains open.** The statements concern exponents and do not imply two-sided bounds at exponent $1/2$.

## What the three vertices do

The labels $4,5$ merge in three steps. A pair that behaves differently is $6,7$. At time 16 their values are 2 and 1. They keep different positions on the cycle forever but their edges already agree.

In general a pair contributes to $B(X)-F(X)$ exactly when both starts reach 1 in different phases. A phase is the unique $j\bmod 3$ for which the label agrees with $T^j(1)$ after an equal number of steps. This follows from [`phase_or_face`](../Collatz/Folded.lean). Edge agreement implies connectivity of the pair. Connectivity alone need not give such agreement by the argument here, since the two paths could enter a different cycle in distinct phases.

For a finite example, compare the 511 pairs with even starts below 1024.

| Ordinary time | Different labels | Different edges |
| ---: | ---: | ---: |
| 0 | 511 | 511 |
| 12 | 261 | 259 |
| 48 | 233 | 170 |
| 96 | 223 | 114 |
| 160 | 186 | 3 |
| 200 | 184 | 0 |

At time 200 all these labels are on the known cycle. The last 184 disagreements persist. The following Lean command reproduces the last column after building the project.

```lean
import Collatz
open Collatz
#eval [0,12,48,96,160,200].map (fun t => (t,finiteMiss t 1024))
```

## A finite counting problem

Let $F_t(X)$ count unequal edges at time $t$ with the same convention on starts. This is the executable function [`finiteMiss`](../Collatz/EdgeTest.lean). It decreases weakly with $t$ and attains the minimum $F(X)$ for every fixed $X$. The proof gives no effective bound on the minimizing time. The [binary pair estimate](BinaryPairs.md) gives a universal $C$ such that

$$ H F_t(X)\le CX\qquad(H\ge1,\ X\ge2^{H^2},\ t\ge 2H^2). $$

For any fixed integer $p\ge4$, [`conjecture_iff_finite_count`](../density/ComponentDensity.lean) says that Collatz is equivalent to the following improvement.

$$
\exists C,M\quad\forall u\ge M\quad\forall X\ge2^{u^{2p}}\quad
\exists t\quad u^{p+4} F_t(X)\le CX.
$$

The time may depend on $X$ and $u$. The established estimate has $u^p$ in place of $u^{p+4}$. No bound on a fixed finite sample, however large, gives the required quantifiers.

To see sufficiency, give the component of 1 one color and everything else another. If $2n$ is absent from the eventual exceptions then $2n$ and $2n+1$ are connected, so both have the color of $n$. Take the dummy zero to have the color of 1. This is precisely the copying hypothesis in the [critical exponent proof](Rate.md). If both colors occur they have positive lower densities and hence forbid the saving. The reverse direction holds since every pair eventually agrees in the known edge under Collatz.

## Why the label obstruction is unconditional

The only external density input needed in this part is positive lower density of the component of 1. The argument allows arbitrarily many other components.

1. Give each label reaching 1 its phase, and give all other labels a fourth value. Write $D$ for changes of this coloring between successive labels. Every such change prevents an equal-time meeting. Each of the three phases has positive lower density because $n,2n,4n$ realize all three whenever $n$ reaches 1. The [relative cell argument](../Collatz/ClockMass.lean) works with powers of eight and six. Powers of eight preserve phase. If there is no change at $2a$, then $a$ and $6a+4=T(2a+1)$ have the same phase. The [pair bound](../Collatz/ClockFace.lean) makes the changes uniformly sparse. It follows that each phase occupies a fixed positive fraction of every sufficiently large $[aL,(a+1)L)$, with a threshold depending on $a$.
2. Suppose the count of $D$ has a fixed power saving. Use the [scale change](Rate.md) with $K=v^2$, $v=u^p$, $t=16K$, band $[8K-3uv,8K+3uv]$ and radius $9u^2+12$. Except for $O(X/u)$ starts, the actual odd count $q$ lies in the band, the translation is less than $9u^2$, and every $z_j=\lfloor3^jn/2^t\rfloor$ in the band starts a constant interval of that radius.
3. The [phase calculation](../Collatz/ClockTransfer.lean) is essential. If $a\equiv2\bmod4$ then $3a+2$ and $T(a)$ agree after one more ordinary step. Passing from $z_{j+1}$ down to $z_j$ therefore changes phase $t+j+1$ to $t+j$. The top phase is zero modulo three. At $j=q$ the ordinary time taken by the shortcut prefix is exactly $t+q$. This cancels the unknown odd count and yields phase zero for $n$.
4. The resulting transfer of phase zero across scales contradicts positive relative density of phase one by the [same summable error argument](../Collatz/ClockObstruction.lean). Thus the bound cannot hold even for $D$.
5. To pass to even starts, let $V$ record all adjacent pairs that never agree on labels. An odd change at $2n+1$ requires a change at $n$ or $2n$, since the pair $2n,2n+2$ advances to $n,n+1$. Thus $V(2X)\le V(X)+2B(2X)+2$ for the corresponding counts with the dummy zero included in $V$. [Iteration](../Collatz/EvenClocks.lean) would pass a saving on $B$ to $V$ and hence to $D$.

This obstruction holds even if a different deadline is chosen for every start. Edge comparison removes the entire contribution from different phases of the known cycle.
