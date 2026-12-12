# Rare misses on windows closer to the critical scale

Use [short-list concentration](CollatzPolyheight.md), SL, [angular outliers](CollatzAngularOutliers.md), AO, and the [growing exponent](CollatzOutlierRate.md), OR. This is a paper argument. Use their notation for $T,f,g_y,V_y$, with $f$ a fixed binary invariant label of natural mean $h>0$. Write
$$
            E(x)=\exp(.154\sqrt{\log\log x}),\qquad
            R(x)=\sqrt x(\log x)^{20},
$$
with unmarked logarithms natural. In particular $E(x)$ grows to infinity more slowly than any fixed positive power of $\log x$.

**Theorem 1.** With $x=\log_2 X$, the fraction $M_X(D)$ of anchors $1\le n\le X$ with no successful start in $[n,n+D)$ satisfies, for every fixed $a>0$,
$$
                  M_X(D)\ll_{a,f} x^{-E(x)}
                  \qquad(\log_2 D\ge aR(x)).                       \tag{1}
$$
Taking $f$ to indicate an ordinary visit to one is unconditional by [positive density](CollatzNaturalDensity.md). This reaches widths $X^{o(1)}$. It improves the [fixed logarithmic saving](CollatzReplicas.md) in this range. The power of the logarithm in the width restriction is not optimized.

## 1. Extending an angular estimate

We give a transfer that can accept stronger bounds at a single range of heights. Let $y\to\infty$ and $J$ be an integer with $aR(y)\le J\le y$, and write
$$
                B_f(J,\epsilon)=
     \sup_{.8J\le v\le J}\Pr_s\{|V_v(s)-h|>\epsilon\}.
$$
For every fixed $\epsilon>0$,
$$
       \Pr_s\{|V_y(s)-h|>2\epsilon\}
               \ll_{\epsilon,a} B_f(J,\epsilon)
                               +\exp(-c_a(\log y)^2) .             \tag{2}
$$

Throughout this argument keep the list length $J$ fixed while varying the height. In SL use $L=\log k$ and the version allowing a fixed positive factor in the lower bound on $J$.

At current height $v>J$ apply SL (1) with $k=\lfloor v/10\rfloor$. Restrict the averaging count to $|Q-k/2|\le\sqrt k\log k$ and renormalize, changing a bounded expectation by $O(\exp(-c(\log y)^2))$ since $v\ge J\gg\sqrt y$. Iterate these transitions until the first height $\le J$. Every height ratio lies between $.9$ and $.99$ for large $y$. Thus there are $O(\log y)$ steps, each at a height $v$ with $\log v\gg\log y$ and $J\ge a R(v)$. The terminal height is at least $.9J$.

The one-step error is the sum of a function of supremum $O_a((\log y)^{-1.1})$ and one of $L^1$ norm $O_a(\exp(-c(\log y)^2))$. The former errors sum to $o(1)$. The latter bounds may be summed and then averaged over height paths because all weights are independent of $s$. The terminal error $V_v-h$ is likewise the sum of a function of supremum $\epsilon$ and one of $L^1$ norm at most $B_f(J,\epsilon)$. Apply Markov at tolerance $\epsilon/2$ to the $L^1$ errors to get (2).

In OR §3 the actual terminal estimate for fixed tolerance and $.8J\le v\le J$ is $O_{\epsilon,f}(J^{-5E(J)})$, using $A=10E(J)$ in that proof. The lower height cutoff there is $o(J)$. Hence for $aR(y)\le J\le y$, the right side of (2) is
$$
                     O_{\epsilon,a,f}\big(y^{-2E(y)}\big),         \tag{3}
$$
since $\log J\ge(\tfrac12+o(1))\log y$, $E(J)/E(y)\to1$ uniformly, and $E(y)=o(\log y)$.

## 2. From real phases to normalized powers

For any fixed $C>0$, the probability that a fraction at least $\epsilon$ of the first $J$ labels at $w_j=\lfloor2^{y+\{s+j\alpha\}}\rfloor$ disagree with some label at positive integer distance at most $C$ to either side is $O_{\epsilon,C}(e^{-c_{\epsilon,C}J})$ when $aR(y)\le J\le y$. This is the argument of AO §6. Take a fixed number $k_0$ of bits so that a failure of counted merger with any of these neighbors has probability at most $\epsilon/10$ by FP (3) in SL. Split into a bounded number of chunks of lengths comparable to $J$ and at most $y/20$, translating the angle for each. On pieces with $p_j=\lfloor s+j\alpha\rfloor$ fixed use a period of length $2^{k_0+\max p_j}$, at most $2^{y/2}$. Within any residue class modulo $2k_0$, the first $k_0$ bits of the next floored input are fresh and uniform after the fractional part and first $p_j$ input bits have been read. This gives the exponential tail by the binomial bound and the full-period comparison. Negative displacements use the same shifted residue test. On actual octaves all arguments are positive.

Now choose $1\le b\le2^L$ uniformly, $L$ a large integer. For any fixed $a>0$ take integer indices $0\le j\le J_0=\lfloor aR(L)\rfloor$. At each index allow any nonempty set of positive integers at distance at most a fixed $C$ from
$$
                     \left\lfloor4b\,3^j/2^{\lfloor\alpha j\rfloor}\right\rfloor .
$$
The fraction of anchors for which fewer than $(h-\epsilon)(J_0+1)$ indices have **all** their choices successful is
$$
                            O_{a,C,\epsilon,f}(L^{-E(L)}).         \tag{4}
$$
Indeed on each octave $2^z\le b<2^{z+1}$ with $L/2\le z<L$ use $v=b+U=2^{z+s}$ for a uniform $U$ on $[0,1)$. The angular density is at most two. Apply (3) at $y=z+2$ with $J=J_0+1$ and tolerance $\epsilon/2$. The relevant angular input multiplied by one or two according to the wraparound is within $C+12$ of every allowed choice by [the bounded displacement calculation](CollatzLogProbes.md). For the case of a factor two, a label at any bounded displacement from $2w_j$ is compared to $f(2w_j)$ using the same period test as above, applied with one additional prescribed low bit. More explicitly, the uniform word at $w_j$ gives an even word uniform among the even residues at $2w_j$. Any fixed-displacement merger exception there costs at most twice its unconditional bound, so one need only enlarge $k_0$. Thus both factors are covered even if some choices depend on the anchor. Sum over octaves and charge all omitted anchors, including the one upper endpoint, to $O(2^{-L/2})$. This proves (4), since $(z+2)^{-2E(z+2)}\ll L^{-E(L)}$ uniformly.

## 3. Windows and the cubic tests

For (1) use dyadic octaves $2^z\le n<2^{z+1}$ with $x/2\le z\le x$, allowing a full last octave. Take $l=\lfloor aR(z)\rfloor$, $D'=2^l$, $y=z-l+6$, $J=\lfloor l/100\rfloor$. Then $D'\le D$, $y\sim z$ and $J\ge(a/200)R(y)$ for large $z$. Apply (3) and the neighbor estimate of §2 with tolerance $h/4$. As in AO §6 this gives some index with a successful unit among $w_j+3,\ldots,w_j+8$. For $n=\lfloor 2^{z+s}\rfloor$ the inverse time $t_j=\lfloor z-y+s+j\alpha\rfloor$ is at least $l-6\ge4j$, enough by [the uniform inverse budget](../formal/Collatz/PowerUnit.lean). Its preimage lies strictly above $2^{z+s}$ and at most $D'/4$ above it by the same inverse numerator estimate as in AO. This proves (1) after the bounded angular change of density and the octave sum, again using the factor two in (3).

Now specialize $f$ to the label of visiting 1 and take $L=m^3$ in (4). The [prescribed unit test](CollatzPowerCost.md) has an ordinary finite deadline $k$ with
$$
            \frac{F(m^3,m^2,k)}{2^{m^3}}
                     \ll_f (m^3)^{-E(m^3)} .                       \tag{5}
$$
Indeed only the initial $O(m^{3/2}(\log m)^{20})$ indices are needed, eventually fewer than $m^2$. A finite sample has a finite maximum first visit over its successful starts. No effective bound on $k$ follows. The same estimate for consecutive windows follows from (1) with $X=2^{m^3}$ and $D=2^{m^2}$, again allowing a common finite deadline.

This is smaller than $m^{-A}$ for every fixed $A$, but the [sufficient test](CollatzCoverageRate.md) asks for a bound below $2^{-m}$ for arbitrarily large $m$. The displayed upper bound leaves that step open.
