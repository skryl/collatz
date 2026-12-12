# Odd inputs and the minimum time to merge a Collatz block

Let $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. Write $P_B(x)$ for the number of odd inputs to the first $B$ steps, stopping at the first visit to 1 if it comes earlier. An input equal to 1 is never counted. Set
$$
 \alpha=\log_2 3,\quad d=1-\alpha/2,\quad
 c_0=\frac{d}{d+\alpha},\quad W_c=1+(\alpha-1)c,
 \quad b_c=c+\frac{W_c}{d},\quad r_c=c+\frac{W_c}{2d}.
$$

**Theorem.** Fix $C\ge1$. In every interval $I$ of $2^a$ consecutive positive integers,
$$
 \max_{x\in I} P_{\lceil Ca\rceil}(x)
     \ge (q_C(c)-o(1))a,
 \qquad q_C(c)=\min\{(C+c)/2,r_c\}.                     \tag{1}
$$
The conclusion holds with $c=c_0$ by an elementary argument and with $c=1$ by the $p$-adic Subspace Theorem. The error is uniform in the location of the interval. With $c=1$, (1) reads
$$
                 q_C(1)=\min\{(C+1)/2,1/d\}.
$$

For a **balanced merger** the endpoints at a common shortcut time $b$ agree, as do the odd-input counts $r$. Here the map continues through any visit to 1. Let $t_{\min}(D)$ be the least possible $b$ over blocks of $D$ consecutive positive integers. Let $D_{\max}(r)$ be the largest possible block at fixed common count $r$, allowing any $b$. Also let $D_1(r)$ be the maximum block length when every member reaches 1 with at most $r$ odd inputs, allowing different counts and times. For either value of $c$,
$$
 \max(D_{\max}(r),D_1(r))\le 2^{(1/r_c+o(1))r},
 \qquad t_{\min}(D)\ge (b_c-o(1))\log_2 D.             \tag{2}
$$

| Proof | $r_c$ | $b_c$ | $1/r_c$ |
|---|---:|---:|---:|
| Elementary | 2.688364 | 5.260956 | 0.37197347 |
| Subspace Theorem | 4.818842 | 8.637683 | 0.20751875 |

The displayed decimals are rounded. The previous general ceiling in [paper 287, Theorem 2](https://rstation.ai/problems/collatz/papers/287) is $2^{r+1}-1$. The counting argument here uses multiplier records as in [Weaver, paper 191 v2](https://rstation.ai/problems/collatz/papers/191/v2). We give the word counts directly for a progression of stride $3^A$. When that stride remains large, the arithmetic separation used in [Weaver, paper 30 v2, Lemma 11.1](https://rstation.ai/problems/collatz/papers/30/v2) and [the earlier record argument](CollatzRecordDepth.md) allows us to count the next words using arcs on the circle.

## 1. A common reduction

Choose integers $A,h>0$ with $A+h=a$. The members of $I$ congruent to $-1$ modulo $2^A$ are
$$
             z_t=2^A(m+t)-1,\qquad 0\le t<2^h
$$
for some positive integer $m$. For large $A$ their first $A$ inputs are odd and exceed 1. The resulting states are
$$
                        Y_t=3^A(m+t)-1.
$$
Use the subsequent orbit from $Y_t$, continuing through any visit to 1. Let $p(j)$ count its odd inputs in $j$ steps and set
$$
 u(j)=j-\alpha p(j),\qquad
 T^j(Y_t)=2^{-u(j)}Y_t+F(j),\qquad
 F(j)=\tfrac12\sum_{i=1}^j e_i2^{u(i)-u(j)},              \tag{3}
$$
where $e_i$ indicates an odd input at step $i$ numbered from one. The formula follows by propagating each added half through the later steps. At the first crossing of a positive depth $v$ the value $u(j)$ belongs to $[v,v+1)$, because the positive increment is one. At this record $0\le F(j)\le j/2$ and the pair $(v,j)$ determines $p(j)$ uniquely since $\alpha>1$. These record bounds include depth zero at time zero.

Write $W=\alpha A+h$. Fix the time cutoff $H=\lceil(C+12)a\rceil$. For a depth $v_*>0$ to be chosen, let $n_*$ be its first crossing time, possibly infinite. We will show that for all but $o(2^h)$ indices $t$,
$$
       p(n)\ge n/2-E\qquad(0\le n\le\min(H,n_*)).       \tag{4}
$$
At a crossing $n_*\le H$ this implies
$$
 n_*\ge(v_*-\alpha E)/d,\qquad
 p(n_*)\ge v_* /(2d)-E/d,                              \tag{5}
$$
since $u(n_*)\le dn_*+\alpha E$ and $1+\alpha/(2d)=1/d$.

We choose a sequence of deterministic increasing depth thresholds from zero to $v_*$. At a threshold $v$ first reached at time $j$, consider the next threshold $v+dL$ for a positive real $L$. For any $k$ steps from $j$ through or before that crossing the odd count $s$ in those steps satisfies
$$
         k-\alpha s\le dL+1.
$$
Thus $s\ge k/2-O(1)$ if $k\ge L-1$. For shorter segments we count parity words. At length $k$ the words are in bijection with initial residues modulo $2^k$. Indeed, lifting a residue by $2^k$ leaves the first $k$ parities unchanged and adds the odd integer $3^s$ to the resulting state, giving opposite next bits. The fraction of words with $s<k/2-z$ is at most $\exp(-2z^2/k)$ by the binomial tail inequality. We use these estimates also for partially completed segments.

## 2. Elementary counting after the stride has contracted

Take $A=\lfloor c_0 a-a^{2/3}\rfloor$, $h=a-A$, and let $B=100\log_2 a$. The first threshold is
$$
                  v_1=dh-\sqrt{hB}.
$$
For large $a$ it exceeds $\alpha A$, since $dh-\alpha A\ge(d+\alpha)a^{2/3}$. Every prefix length $k\le h$ from $Y_t$ has exactly uniform words over the $2^h$ indices by odd stride. Except on a fraction at most $h\exp(-2B)$ they all have $s\ge k/2-\sqrt{hB}$. Longer lengths until the first crossing satisfy the deterministic estimate of Section 1 with $L=v_1/d<h$.

At a threshold $v\ge v_1$ put $L=W-v$. While $L>B$, use $v+dL$ as the next threshold. The remaining lengths $L$ form a geometric progression of ratio $1-d$. The final threshold $v_*$ has $0<W-v_*\le B$. In particular the number of segments is $O(\log a)$.

Fix a crossing time $j\le H$ at the start of such a segment. The corresponding endpoints are integers of the form
$$
      y=2^{-u(j)}(3^A m-1)+S t+F(j),
      \quad S=3^A 2^{-u(j)},\quad
      2^{L-1}<2^h S\le2^L,\quad S\le1 .
$$
They span an interval of length $O_C(2^L)$ by (3), since $L>B$. Any fixed $y$ has $O_C(a/S)$ preimages because $0\le F(j)\le H/2$. For a prescribed next word of length $1\le k<L-1$ there are $O_C(2^{L-k})$ possible integers $y$ in its residue, hence at most $O_C(a2^{h-k})$ possible indices $t$. No conditional independence of the word and the crossing is assumed.

For this $j,k$ the fraction of indices violating $s\ge k/2-\sqrt{LB}$ is $O_C(a\exp(-2B))$. Sum over all segments and $j,k\le H$, giving $o(1)$. The deterministic estimate covers the longer lengths. Adding the errors from completed segments and a possible last partial one proves (4) with $E=O_C(\sqrt{a\log a})$, by summing a geometric series of square roots. We have
$$
            A/a\to c_0,\qquad v_*/a\to W_{c_0}.
$$

## 3. Counting while the stride is still large

We give a second choice of $A$ and thresholds. This proof uses the following separation fact. For fixed $\rho,\varepsilon>0$, all sufficiently large integers $R$, and positive integers $h,N$ with $\rho R\le h<N\le\alpha R$,
$$
        \|l3^R/2^N\|>2^{-(1+\varepsilon)h}
           \qquad(1\le l\le 2^h),                        \tag{6}
$$
where the double bars denote distance to the nearest integer. To verify it, a violation gives $x_1=l3^R$ and $x_2=p2^N$ with $p$ a positive nearest integer to $l3^R/2^N$. These integers are distinct since $2^N$ cannot divide $l$. At infinity use linear forms $X_1-X_2,X_2$, and at 2 and 3 use the two coordinates. The product of the six corresponding absolute values is at most
$$
  2^{N-(1+\varepsilon)h}\,2^{h+1}3^R\,2^{-N}3^{-R}
                        =2^{1-\varepsilon h}.
$$
The projective height is at most $2^{4R}$ by integrality and the Euclidean norm bound. The product of the vector norms at these three places is at least that height. Dividing by its square gives the normalized inequality of the [$p$-adic Subspace Theorem, Adamczewski and Bugeaud, Theorem E](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=9), with exponent $-2-\eta$ for some fixed $\eta>0$. Infinitely many violations would force $x_2/x_1$ constant on an infinite subsequence, impossible since $0<|1-x_2/x_1|\le2^{-(1+\varepsilon)h}$. This proves (6).

Take $h=\lfloor\delta a\rfloor$, $A=a-h$ for small fixed $0<\delta<1/4$. Use the thresholds
$$
           v_i=i d h,\qquad
           0\le i\le J=\left\lfloor\frac{\alpha A-h}{dh}\right\rfloor,
           \qquad v_*=v_J.
$$
Here $L=h$ in Section 1. Fix $0<\gamma<1$ and choose $0<\varepsilon<\gamma^2$. For each crossing of $v_i$ with $i<J$, fix its time $j\le H$ and a next length $1\le k<h-1$.

If $j+k\le h$, each prescribed next word occurs for at most $2^{h-k}$ indices, even before imposing the crossing. Otherwise put $R=A+p(j)$ and $N=j+k$. Since $u(j)<v_i+1$ and $k<h-1$,
$$
           h<N=\alpha p(j)+u(j)+k\le\alpha R.
$$
Also $A\le R\le A+H$ and $h\ge\rho R$ for some fixed $\rho>0$. A prescribed word fixes a residue $y_0$ of the endpoint $T^j(Y_t)$ modulo $2^k$. By (3) the points
$$
        \left\{\frac{3^R(m+t)}{2^{j+k}}\right\}
$$
then lie in a single arc on the circle of length at most $O_C(a2^{-k})$, since the other terms are a fixed shift and $F(j)/2^k$. The points for distinct $t$ are separated by (6). Thus this word can occur at that crossing time for at most
$$
          1+O_C(a 2^{(1+\varepsilon)h-k})
                           =O_C(a 2^{(1+\varepsilon)h-k})
$$
indices. The estimate includes the case in which the arc bound is greater than one.

The fraction of indices with $s<k/2-\gamma h$ is therefore $O_C(a2^{\varepsilon h}\exp(-2\gamma^2h))$. Summing over $j,k$ and the bounded number of thresholds still gives $o(1)$. Use the deterministic estimate for $k\ge h-1$. This proves (4) with $E\le J(\gamma h+O(1))=O(\gamma a)+O_\delta(1)$. Here
$$
              A/a=1-\delta+o(1),\qquad
              v_*/a=\alpha+O(\delta)+o(1).
$$
We take $a\to\infty$ with $\delta,\gamma$ fixed, then let $\gamma,\delta$ decrease to zero. No uniformity in the separation theorem as its parameters vary is needed.

## 4. Counts, mergers and first arrivals

For either choice take an index $2^{h-2}\le t<2^{h-1}$ satisfying (4). We have $\log_2Y_t\ge W-3$. At the first visit to 1 its multiplier depth is at least $\log_2Y_t$ by (3). Thus that visit requires crossing $v_*$ first, since $W-v_*>3$ for large $a$ in both constructions. In Section 2 this last difference exceeds $(1-d)B$ by the choice of the final step.

Put $n=\lceil Ca\rceil-A$. If no crossing of $v_*$ has occurred by $n$, the odd count before the deadline is at least $A+n/2-E$. Otherwise (5) yields a count of at least $A+v_* /(2d)-E/d$ before the deadline and no later than the first visit to 1. Taking the indicated limits gives (1). Choosing $C=12$ proves the bound for $D_1$ in (2) by taking $a=\lfloor\log_2 D\rfloor$.

For a merger of a block of length $D$ use the same $a$ and the first $2^a$ members. A balanced merger cannot occur by time $a$, since the block contains both opposite constant parity words of that length. At the merger time $b$ let $l=b-A>0$. The remaining count $p(l)$ and the endpoint at $l$ from $Y_t$ agree across the selected family. By (3),
$$
          2^{u(l)}T^l(Y_t)=Y_t+\tfrac12\sum_{i=1}^l e_i2^{u(i)} .
$$
Comparing with $t'=2^h-1$ gives
$$
    \tfrac12 p(l)\,2^{\max_{i\le l}u(i)}
                   \ge Y_{t'}-Y_t\ge 2^{W-1}.
$$
For the lower bound on $b$ we may assume $b\le12a$, and then this forces a crossing of $v_*$ by $l$ since $W-v_*\gg\log_2 a$ with a sufficiently large coefficient. Equation (5) gives $b\ge A+(v_*-\alpha E)/d$. For the lower bound on $r$ we may assume $r\le12a$. Again a crossing is forced by $l$, even if the merger time is arbitrarily large. If $n_*\le H$ apply (5). Otherwise $p(H)\ge H/2-E$ by (4), and $l\ge n_*>H$. This also gives the required count. Thus $r\ge(r_c-o(1))a$ and $b\ge(b_c-o(1))a$, proving (2). The corresponding common ordinary time is at least $(b_c+r_c-o(1))\log_2 D$.

Finally, if all members $x\ge X$ of a run first reach 1 in at most $\log_2 X+K$ ordinary steps, their individual odd counts are at most $K/\log_2 6$. Indeed, each odd input $y$ contributes $\log_2 6+\log_2(1+1/(3y))$ to the excess over $\log_2 x$. Consequently the run length is at most
$$
                   2^{(1/(r_c\log_2 6)+o(1))K}.
$$
For $K=0.1\log_2 X$ the elementary estimate is $X^{0.014389899+o(1)}$ and the Subspace Theorem estimate is $X^{0.008027922+o(1)}$, rounding upward. The same bounds hold for individual deadlines $1.1\log_2 x$ in $[X,2X)$ by adding a constant to $K$. These are restrictions on early arrivals, with no assumption of universal convergence.

## Appendix. A bound after sparse deletions

**Theorem (sparse deletions).** Fix $0\le\theta<1$ and let $p_\theta\in(1/2,1]$ solve
$$
 H_2(p_\theta)=\theta,\qquad
 H_2(x)=-x\log_2 x-(1-x)\log_2(1-x),
$$
with $0\log_2 0=0$. From an interval of $D$ consecutive positive integers delete at most $D^{\theta+o(1)}$ arbitrary members and denote the remaining set by $S$. Put $a=\lfloor\log_2 D\rfloor$ and $\pi=p_\theta$. For each fixed $C\ge1$, as $D\to\infty$,
$$
 \max_{x\in S}P_{\lceil Ca\rceil}(x)
 \ \ge\ \left(\min\left\{\pi+\frac{C-1}{2},\frac{\pi}{d}\right\}-o(1)\right)a .
$$
If the members of $S$ have a balanced merger at shortcut time $b$ with count $r$, then
$$
 r\ge(\pi/d-o(1))a,\qquad
 b\ge(1+\alpha\pi/d-o(1))a.
$$
The corresponding ordinary time is $b+r$. These bounds use the separation theorem in Section 3 and are uniform in the interval location.

**Proof.** Use the first $2^a$ integers of the interval. Fix $0<\delta<1/4$, let $h=\lfloor\delta a\rfloor$, $A=a-h$ and $P=\lfloor\pi A\rfloor$. Consider all length-$A$ parity words with exactly $P$ odd inputs, continuing the map through 1 for now. Each word specifies one residue modulo $2^A$ and hence a family
$$
 z_t=z_0+2^A t,\qquad Y_t=T^A(z_t)=Y_0+3^P t,\qquad 0\le t<2^h .
$$
The families are disjoint and contain in total
$$
 2^h\binom{A}{P}=2^{[\theta+(1-\theta)\delta]a+O(\log a)}
$$
members by Stirling's formula, also directly for $\pi=1$. Since the number deleted is at most $2^{\theta a+o(a)}$, some family loses only $o(2^h)$ members.

Apply Section 3 to this family with $W=\alpha P+h$, $J=\lfloor(\alpha P-h)/(dh)\rfloor$, $v_*=Jdh$, and $R=P+p(j)$, where $p(j)$ still counts the odd inputs after time $A$. The time of the initial prefix remains $A$. Indeed $3^P$ is odd, and for $j+k>h$ the points to separate are now $3^Rt/2^{j+k}$ modulo one, since $Y_0$ gives a common translation at fixed crossing time. We still have $j+k\le\alpha R$, $P\le R\le P+H$ and $h\ge\rho R$ for fixed $\rho>0$. Thus (4) holds outside $o(2^h)$ exceptions, with the same $E=O(\gamma a)+O_\delta(1)$.

Choose a retained index $2^{h-2}\le t<2^{h-1}$ satisfying (4). For every $0\le i\le A$,
$$
 T^i(z_t)\ge 2^{-i}z_t\ge 2^{a-2-i}\ge 2^{h-2}>1 .
$$
Hence all $P$ initial odd inputs count before any first visit. Also $Y_t\ge 2^{W-2}$ and $W-v_*\ge2h$, so a visit to 1 requires the last crossing. Section 4 with $n=\lceil Ca\rceil-A$ gives the lower bound $\min\{P+n/2-E,P+v_* /(2d)-E/d\}$ on the count.

For a merger take a second retained index $t'\ge3\cdot2^{h-2}$. The distinct endpoints at $A$ force $b>A$. Their difference $Y_{t'}-Y_t\ge2^{W-2}$ forces a crossing by $b-A$ on the first path whenever $b\le12a$ or $r\le12a$, by the same nonnegative sum comparison as in Section 4. For $b\le12a$ this gives $b\ge A+(v_*-\alpha E)/d$. For $r\le12a$ we have $r\ge P+v_* /(2d)-E/d$ if $n_*\le H$, and $r\ge P+H/2-E$ otherwise. Take $a\to\infty$ with $\delta,\gamma$ fixed, then let $\gamma,\delta$ tend to zero. Now $P/a\to\pi$ and $v_*/a\to\alpha\pi$ in these successive limits, giving the claims.

**Missed deadlines.** If all retained starts are at least $X$ and reach 1 by ordinary time $\log_2 X+K$, take $C=12$ and use the clock identity of Section 4. Then
$$
 \log_2 D\le\left(\frac{d}{p_\theta\log_2 6}+o(1)\right)K .
$$
For example, every interval of $D=\lfloor X^{0.0101}\rfloor$ consecutive integers in $[X,2X)$ contains more than $D^{0.72}$ starts that fail to reach 1 by their individual deadlines $1.1\log_2 x$, for sufficiently large $X$. Otherwise delete those misses and take $K=0.1\log_2 X+1.1$, $p_\theta=0.8$. This is allowed since $H_2(0.8)>0.72$, and contradicts $0.1d/(0.8\log_2 6)<0.0101$. Missing a deadline leaves eventual convergence undecided.
