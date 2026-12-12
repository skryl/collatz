# How sparse are starts that reach 1 within ten percent of the minimum time?

Use the ordinary Collatz map $C$, which sends odd $n$ to $3n+1$ and even $n$ to $n/2$. Write $\tau(n)$ for the first time the orbit reaches 1, with value infinity on a nonconvergent orbit.

**Bound.** As $X\to\infty$,
$$
 \#\{X\le n\le3X:\ \tau(n)\le1.1\log_2 n\}=O(X^{0.1799}).
$$
Consequently the proportion of integer anchors $m\in[X,2X)$ for which $[m,m+\lfloor X^{0.82}\rfloor)$ contains even one such $n$ is $O(X^{-0.0001})$. The proof is elementary and requires no density or synchronization assumption. The bound concerns a deadline on first arrival. An integer that misses the deadline may still reach 1 later.

## Counting inverse paths

If $n$ first reaches 1 at ordinary time $h$ and has $s$ odd inputs before that time, multiplication of the factors by which each step changes its input gives
$$
 h-\log_2 n=s\log_2 6+\sum_{\substack{0\le i<h\\ C^i(n)\ {\rm odd}}}
                    \log_2(1+1/(3C^i(n))).
$$
In the range above, $h\le H=1.1\log_2(3X)$ and $s\le S=0.1\log_2(3X)/\log_2 6$.

Read a first-arrival path backwards, starting at the odd integer 1. Each inverse move between odd integers is $I_e(v)=(2^e v-1)/3$ for an integer $e\ge1$, and takes $e+1$ ordinary steps in the forward direction. After $s$ such inverse moves, multiply by $2^r$ for $r\ge0$. This accounts for every positive start; allowing extra words that revisit 1 can only increase the count. Every intermediate odd state that must admit another inverse move is a unit modulo 3.

Choose $0<z<1$ and give a move of ordinary length $u$ weight $z^u$. To obtain a unit as the next inverse state, $2^ev$ must be 4 or 7 modulo 9. For a given unit $v$ there are two allowed residues of $e$ modulo 6, both of the same parity. In the representatives $1,\ldots,6$, their smaller member is at least 1 and the larger is at least 3. Thus the total weight of these options is at most
$$
                 A(z)=\frac{z^2+z^4}{1-z^6}.
$$
On the last inverse move the output may also be divisible by 3. Integrality still fixes the parity of $e$, so its weight sum is at most $B(z)=z^2/(1-z^2)$. The subsequent dyadic multiplier contributes at most $(1-z)^{-1}$.

It follows, by multiplying uniform bounds for the choices at each vertex, that the summed weight over all words with $s\ge1$ inverse odd moves is at most $A(z)^{s-1}B(z)/(1-z)$. A word of length at most $H$ has weight at least $z^H$. The words with $s=0$ are the powers of two. Therefore, for any fixed $z$ with $A(z)>1$, the desired count is
$$
 O_z\!\left( z^{-H} A(z)^S+\log(3X)\right)
 =
 O_z\!\left(X^{E(z)}+\log(3X)\right),\qquad
 E(z)=-1.1\log_2 z+\frac{0.1}{\log_2 6}\log_2 A(z).
$$
For $z=193/200$, $A(z)>9$ and $E(z)=0.1812637\ldots<0.182$. This already gives a vanishing fraction of windows of width $X^{0.81}$. A two-move count improves the exponent further.

## A two-move count

For each unit $v$ modulo 27, enumerate $1\le e\le18$ for which $w=(2^ev-1)/3$ is an integer prime to 3, and $1\le f\le6$ for which $(2^fw-1)/3$ is again an integer prime to 3. Sum $z^{e+f+2}$ over the allowed pairs. Divide by $(1-z^{18})(1-z^6)$ to include all exponents: $2^{18}\equiv1\pmod{27}$ preserves $w\bmod9$, and $2^6\equiv1\pmod9$ preserves integrality and the unit condition at the second move. There are 18 initial residues to check. At $z=193/200$ the largest resulting two-move sum is less than 83, by exact rational arithmetic. [Reproducible certificate](../checks/verify_fast_window_barrier.py)

Group the first $s-1$ internal moves in pairs. One possible leftover internal move, the final odd move, and the initial forward halvings contribute only fixed factors. The previous counting inequality thus holds with $83^{s/2}$ in place of $A(z)^s$, up to a constant. Summing to $S$ gives exponent at most
$$
       -1.1\log_2(193/200)
        +\frac{0.1}{2\log_2 6}\log_2 83
        =0.17984916\ldots<0.1799 .
$$
For a window of width $W$, each eligible integer occurs in at most $W$ windows. All the integers tested lie in $[X,3X]$ for large $X$. Multiplying the count by $W=\lfloor X^{0.82}\rfloor$ and dividing by the number of possible anchors proves the assertion.

## A longer deadline

Keeping track of both possible unit classes also yields a power saving at deadline $2.6\log_2 n$. Give odd states of classes 1 and 2 modulo 3 auxiliary weights $z$ and $1$, respectively. Multiply every internal transition weight by the weight of the child divided by the weight of its parent. These factors telescope along any word and change its total weight by at most a fixed factor $1/z$ in either direction.

For a parent of class 1 the first exponent of the correct parity is 2, and for a parent of class 2 it is 1. In both cases $z^{e+1}$ divided by the parent's auxiliary weight starts at $z^2$ for that first exponent. On increasing $e$ by two, the integral child $w=(2^e v-1)/3$ is replaced by $4w+1$. Its residue modulo 3 therefore advances cyclically. One of the three resulting children is ineligible for an internal step; give it weight zero. Over a cycle the remaining weights are a cyclic ordering of $z,1,0$. It follows that the total weighted branching factor is at most
$$
 A_*(z)=\frac{z^2}{1-z^6}\max\{z+z^2,\ 1+z^5,\ z^3+z^4\}.
$$
At $z=23/30$ this is strictly less than 1 (approximately $0.998971$). Summing over **all** numbers of internal moves now costs a finite constant. The last move and the initial forward halvings still have bounded weight sums. The number of all positive starts reaching 1 within $H$ ordinary steps is thus $O((30/23)^H)$. In particular,
$$
 \#\{X\le n\le3X:\tau(n)\le2.6\log_2 n\}
 \ll X^{2.6\log_2(30/23)}=O(X^{0.997}).
$$
Almost every window of any prescribed width $X^{o(1)}$ therefore misses every start meeting this longer deadline as well. At the shorter deadline, using $A_*$ in place of $A$ with $z=193/200$ reduces the exponent $0.181264$ above to $0.180243\ldots$.

## Relation to the coverage problem

The construction in the companion note puts runs sharing a first arrival by $1.1\log_2 X$ into every much wider search interval. It is compatible with the rarity just proved. Covering almost every additive window of width $\exp(o(\sqrt{\log X}))$ must use later arrivals on a density-one set of anchors if it is to establish a visit to 1. [Companion existence theorem](CollatzRoutedFastRuns.md)

The count uses the classical inverse-tree approach. The rational estimate above is an independently reproducible bound for these particular deadlines. [Applegate and Lagarias, inverse-tree bounds](https://doi.org/10.2307/2153345) · [Rational checks](../checks/verify_fast_window_barrier.py)
