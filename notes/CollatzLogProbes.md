# How many normalized powers suffice for a logarithmic saving?

This is a paper argument using [the simultaneous comparison](CollatzReplicas.md) (RC), [negative association](CollatzNegativeGaps.md) and [the aligned transfer](CollatzPowerTest.md). Put $\alpha=\log_2 3$. Take the label $f$ of reaching 1, of natural mean $h$. Sample $b$ uniformly from $1,\ldots,2^L$. An index $j\ge0$ gives the integer
$$
     r_j(b)=\left\lfloor 4b\,3^j/2^{\lfloor\alpha j\rfloor}\right\rfloor.
$$
At each requested index one may test any nonempty subset of the positive integers at distance at most $C$ from $r_j(b)$, for fixed $C\ge3$. Choices of these nearby points may use the orbits. The **index set** $I$ must be deterministic. Let $P_L(I)$ be the probability of finding no success. A visit at any finite time counts. For the prescribed units $u_j(b)$ of [the Lean test](../formal/Collatz/PowerUnit.lean) this is the minimum, over all ordinary finite deadlines, of the corresponding missed fraction. Indeed a finite set of successful starts has a finite maximum first arrival. No effective bound on that deadline is used here.

## 1. The optimal number of probes in a short index range

Assume $0<h<1$. Let $q=1-h$ and let $Q_h(S)$ be the chance of no marks at time one for the coalescing Brownian motions of [the rotation profile](CollatzRotationProfile.md) started from $S$. Thus if $K$ classes survive, the conditional chance of this event is $q^K$. Logs without subscripts are natural.

**Theorem 1.** There is a constant $c_h>0$ with the following properties. For $1\le m\le c_h\log L$, uniformly for all sets $I\subset[0,L^{.52}]$ of $m$ integer indices and every fixed $B>0$,
$$
              P_L(I)=\big(1+O_{B,C,f}((\log L)^{-B})\big)
                               Q_h(I/\sqrt L).                       \tag{1}
$$
In particular $P_L(I)\ge(1-o(1))q^m$. The bound is attained up to relative $o(1)$ by taking
$$
             I=\{i\lceil\sqrt L\log L\rceil:0\le i<m\}.
$$
Hence $\Theta(\log L)$ indices are necessary and sufficient to save a fixed positive power of $L$ in this range. More precisely for $m=\lfloor c\log L\rfloor$, $0<c<c_h$, the minimum is $(1+o(1))q^m=L^{-c|\log q|+o(1)}$. For $h=1$ there are no misses by the [density theorem](CollatzNaturalDensity.md).

**Passage to angles.** On each octave $2^x\le b<2^{x+1}$, with $L-x=O(\log L)$, add an independent uniform $[0,1)$ variable to $b$ to obtain $v=2^{x+s}$. Then $s\in[0,1)$ has density $(\log 2)2^s$. Write $g_z(s)=f(\lfloor2^{z+\{s\}}\rfloor)$. For each $j$ we can use $g_{x+2}(s+j\alpha)$ in place of **every** allowed test at the index, with disagreement probability $O_C(1/\sqrt L)$. Indeed the integer with that label, multiplied by $2^{\lfloor s+\{\alpha j\}\rfloor}$, is within 2 of $4v\,3^j/2^{\lfloor\alpha j\rfloor}$, and the multiplication by two preserves the label. Both that integer after multiplication and the allowed tests are within $C+12$ of $\lfloor 4v\,3^j/2^{\lfloor\alpha j\rfloor}\rfloor$. This last floor has mass $O(2^{-x})$ per integer on an interval of length $O(2^x)$. Apply [Fair pairs](CollatzFairPairProof.md) (3) for each bounded displacement with $\lfloor x/2\rfloor$ steps, covering by full binary periods. Include incomplete periods at cost $O(2^{-x/2})$. Summing gives a joint error $O_C(m/\sqrt L)$ with no assumption on how the nearby values are chosen.

**A relative estimate by cardinality.** Apply the weighted RC (5) at rank $z=x+2$. Here $m$ is smaller than $z^\tau$ and the index diameter is below $z^{.53}$. In the proof of RC Theorem 2, up to the use of Jensen, no diameter estimate is needed for the sandwich by $Q_{h\pm\Delta}$ when $m=O(\log L)$. Indeed there are at most $m$ factors after freezing the partition, so the total integrated clipping error is $O(m z^{-a})$ for a fixed $a>0$, for every $\Delta=O_{B',f}((\log z)^{-B'})$ furnished by the angular estimate. Include the merger and coupling errors there, decreasing $a$ if needed. Thus the additive error is $O_{B',C,f}(L^{-a'})$ for an absolute $a'>0$ independent of $B'$. For each $K\le m$ the clipped products differ from $q^K$ by relative $O_h(m\Delta)$ for $B'>2$.

Changing the starting points $j/\sqrt z$ to $j/\sqrt L$ costs $O(m L^{.02-1}\log L)$ in absolute probability by running both systems together and using pair reflection up to time one. Cover the sample by its top $\lceil 3\log_2 L\rceil$ octaves, at error $O(L^{-3})$ including the single top endpoint. Since $Q_h\ge q^m$, take $c_h$ so small that $q^m\ge L^{-\min(a'/2,1/4)}$. With $B'>B+2$ this gives (1). The proposed separated points lie in the stated range for all large $L$, and their probability of any merger is $O(m e^{-c'(\log L)^2})$ by reflection on adjacent pairs. This proves Theorem 1.

## 2. The sharp rate with a shorter span

**Theorem 2.** Under the same hypothesis, suppose $A=J/\sqrt L\to\infty$ and $A\le b_h\log L$ with $b_h>0$ sufficiently small. For the full list $I=\{0,\ldots,J\}$ of prescribed units,
$$
                       -\log P_L(I)\sim \rho_h A.                  \tag{2}
$$
The same holds if one keeps any deterministic net of $[0,J]$ with mesh $o(\sqrt L)$, including the distances to the two ends. In particular $O(A\,w(A))$ indices suffice for any function $w(A)\to\infty$.

For the upper bound on the missed probability it is enough to take fixed finite grids repeated along the interval. Fix $T>0$ and a subdivision $0=t_0<t_1<\cdots<t_r=T$. Choose from the net a closest point to each $\sqrt L(iT+t_j)$ for $0\le i<\lfloor A/T\rfloor$ and $0\le j\le r$, using a common selection at shared endpoints. This gives $O_{T,r}(\log L)$ positions. Apply the passage to angles from §1 and the **diameter** version of RC Theorem 2, with $b_h$ reduced if necessary, independently of $T,r$. In fact the diameter is at most $2b_h\log z$ in the Brownian units of each octave and the dimension is eventually below $z^\tau$. The change to $\sqrt L$ and the octave tail cost a negative power of $L$, negligible by the Brownian interval lower bound $q e^{-\rho_h A}$ for every such finite list. We therefore obtain the Brownian probability of the selected set up to relative $o(1)$.

The number of survivors is one plus the number of positive adjacent gaps. On each translated copy of the grid multiply $q$ over the positive gaps internal to it. These products are nonnegative nonincreasing functions of disjoint sets of gap indicators. By negative association the expectation of their product is at most the product of their expectations. Each expectation is $Q_h(\{t_0,\ldots,t_r\})/q+o(1)$ uniformly by pair reflection, because the selected points have scaled deviations $o(1)$. Hence
$$
   \liminf\frac{-\log P_L(I)}A
        \ge -T^{-1}\log\!\left(Q_h(\{t_0,\ldots,t_r\})/q\right).
$$
Refine the grid at fixed $T$ to obtain $\Psi_h(T)$ in the numerator inside the logarithm. Then send $T$ to infinity. This gives the lower bound $\rho_h$ on the normalized negative logarithm. The argument holds even with the bounded perturbations of §1.

For the reverse inequality use the exact [aligned transfer](../formal/Collatz/PowerTransfer.lean) with $w=\max_{0\le j\le J}(r^*_j-\lfloor\alpha j\rfloor)$, where $r^*_j$ is the [inverse bit cost](CollatzInverseError.md). The maximum is nonnegative. Put $D=4\cdot 2^w$ and $X=2^L D$. For the prescribed units it gives
$$
                    P_L(I)\ge M_X(2D).
$$
Since $r^*_j/j\to\kappa$, we have $w/J\to\kappa-\alpha$ by bounding the finite initial part separately. Thus $\log_2(2D)/\sqrt{\log_2 X}\sim(\kappa-\alpha)A$. Take $b_h$ small enough that RC (1) applies to the new sample. It gives $-\log M_X(2D)\sim\rho_h A$, proving (2). This use of alignment explains why the leading rate has no factor $1/(\kappa-\alpha)$ in list coordinates.

In particular at $L=m^3$, a sublist with only $O(\log m)$ indices among $0,\ldots,m^2$ gives an upper bound $O(m^{-c})$ for some $c>0$ by Theorem 1. The [sufficient test](CollatzCoverageRate.md) asks for a miss probability below $2^{-m}$ on the entire list at arbitrarily large $m$. The logarithmic saving leaves this open.
