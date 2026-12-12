# Steering the lowest Collatz count before all paths have descended

[Biased mergers](CollatzBiasedMerger.md) (BM) · [Directed merger](CollatzDirectedMerger.md) (DM) · [Prefix coverage](CollatzPrefixCoverage.md) (PC)

Keep the notation of BM for a uniform binary anchor and $D$ consecutive starts, $T_D$ the first balanced merger time, $q$ the anchor's odd count at time $N$, and $L=\log D$ using natural logarithms. We prove
$$
       \Pr\{T_D\le N,\ q\le28.973L\}\ge D^{-2.174}
                   \qquad (N=\lceil54.83L\rceil) .                 \tag{1}
$$
The first stage steers only a small family of paths even while exponentially many may remain uncompressed. Newly compressed paths are added in batches. The extra logarithmic likelihood is quadratic in the small bias, whereas the improvement in merger time is linear.

## 1. A curve of bounds

Let $\alpha=\log_2 3$, $a=1/\log 2$, $c=1/\alpha-1/2$ and
$$
       I(z)=(1/2+z)\log(1+2z)+(1/2-z)\log(1-2z).
$$
Fix $T>a$, $0<h<c$ with
$$
      z=c-a/(\alpha T)>0,\qquad
               T I(z)>1+(T-a)I(h).                              \tag{2}
$$
Use any $(\theta,\delta)$ allowed by BM (2). Write
$$
 \begin{aligned}
      G&=(c-h)(T-a),\qquad C_*=T+G/\theta,\\
      F(C)&= C/2-a/2+h(T-a)+\tfrac12(1-\delta/\theta)G,\\
      E&=(T-a)I(h)+\frac{G}{2\theta}(I(\theta)+I(\delta)).
 \end{aligned}
$$
For every $C>C_*$ and $\epsilon>0$ at $N=\lceil CL\rceil$ we claim
$$
     \Pr\{T_D\le N,\ q\le(F(C)+\epsilon)L\}
                            \ge D^{-E-\epsilon}                    \tag{3}
$$
for all sufficiently large $D$.

## 2. Early control

At each path's first slope crossing $3^{q_i(j)}2^{-j}\le 1/D$ tag one representative per distinct endpoint at each date, as in DM §1. At the crossing the centered count is
$$
        q_i(j)-j/2=-aL/2+c(j-aL)+O(1),\qquad j\ge aL.             \tag{4}
$$
There are at most $N^3$ tags. We register one further path at $j_0=\lfloor aL\rfloor$, chosen by the prefix so its initial $j_0$ parities are even. This is possible by the parity bijection and $2^{j_0}\le D$. Its centered count is $-aL/2+O(1)$. Like a crossing tag its $D\lambda+F$ in DM notation is polynomially bounded upon registration, since $D2^{-j_0}<2$. Keep this path whether or not it reaches a crossing soon.

Use fair bits through $j_0$. Divide the time from $j_0$ to $M=\lceil TL\rceil$ into $J$ almost equal intervals, for a fixed large $J$. In each interval control the tags **present at its start**, with the additional path always included. Later tags wait until the next interval. Identical charged states can be represented once.

* Use eight fair sorting intervals of length $\lfloor N/(\log N)^2\rfloor$ as in DM §1. Except on a declared failure with probability $o(1)$, at most $m_*=O(\sqrt N(\log N)^2)$ classes remain among the controlled tags.
* Until interval end, whenever distinct controlled classes are tied in count at the minimum, pick such a pair predictably and take $\lceil(\log N)^5\rceil$ fair bits, truncated at the end. Otherwise the minimum belongs to a unique class. Choose the next bit so this class has odd input with probability $1/2+h$, even if there is only one class. Remove duplicates after each operation. On declared failures use fair bits.

We verify the estimates for this rule. For any tag from registration until $M$ each next parity has conditional probability in $[1/2-h,1/2+h]$. Thus except with arbitrarily small inverse polynomial probability all tags have polynomial bounds on $D\lambda+F$ throughout. Indeed $1/2+h<1/\alpha$, so by Azuma every interval of at least $K\log N$ steps on such a tag has count below its length divided by $\alpha$, with $K$ sufficiently large. Apply this after registration conditional on the prefix, with a union bound over ranks of tags, starting dates and lengths. Expanding the affine recurrence as in BM §3 proves the bounds. In particular equal counts ensure polynomial endpoint differences and the normalized offsets in the fair estimates are polynomial.

Hence the eight fair sorting bounds of DM §1 apply to each controlled list. During the rest of an interval each full pause merges the selected pair with probability at least $3/4$ given the past if the current bounds hold, by [Fair pairs](CollatzFairPairProof.md) (4). One may declare failure at the first violation of the polynomial bounds. The expected number of such pauses is $O(m_*)$ per interval since each merger reduces the class count and there are no additions during the interval. All fair bits from $j_0$ to $M$ therefore cost $o_{\Pr}(L)$ steps in total under this law.

The centered minimum in the controlled list increases in an interval by $h$ times the length, up to $o_{\Pr}(L)$. Indeed when biased it follows the chosen class exactly for that step since counts increase by at most one. Bounded martingale differences control the total discrepancy and fair steps cost at most their number. At the interval end, adding all tags registered since its start $t$ cannot reduce this resulting minimum below
$$
             -aL/2+c(t-aL)-h\Delta+o_{\Pr}(L)
$$
unless it was already lower, where $\Delta$ is the interval length. This follows by (4) and the simultaneous lower parity bound $1/2-h$ up to $o_{\Pr}(L)$ errors by Azuma. Since $c>h$, an induction over the $J$ intervals gives, after adding the final batch,
$$
  \min_{\rm tags}(q_i(M)-M/2)
       =-aL/2+h(T-a)L+O(L/J)+o_{\Pr}(L).                          \tag{5}
$$
Indeed each possible restart at an insertion loses at most $2h$ times the maximal interval length relative to the linear lower bound, and only the **last** restart matters. The additional all-even path gives the upper bound by the parity estimates. Similarly the upper conditional parity bound, (4) and $c>h$ give
$$
  \max_{\rm tags}(q_i(M)-M/2)\le-aL/2+c(T-a)L+o_{\Pr}(L).          \tag{6}
$$

In fact all paths have crossed by $M$ with probability tending to one. Under fair bits any missed crossing forces a count at $M$ greater than $(M-aL)/\alpha$. The probability of any such miss is at most
$$
          \exp((1-TI(z)+o(1))L)
$$
by the binomial Chernoff bound and a union over $D$ starts. Under our law, the log likelihood relative to fair bits through $M$ is at most $((T-a)I(h)+o_{\Pr}(1))L$ by bounded martingale differences, since the conditional cost is $I(h)$ or zero. Thus (2) gives the assertion. We may declare failure on a miss. The tags now represent the whole family.

## 3. Completion and examples

Spend eight more fair sorting intervals before running the active rule of BM §3. The starting time is $t_1=TL+o(L)$ and with high probability the count bounds (5) and (6) persist in centered coordinates, with at most $m_*$ classes. The changed preparation affects none of BM §§4–6. In the short-interval occupation argument there all pre-active steps at registered tags need only a uniform upper parity bound strictly below $1/\alpha$, as provided here, and all simultaneous deviation bounds apply on the same polynomial list. The gap is at most $(G+O(1/J)+o_{\Pr}(1))L$. Thus for sufficiently large fixed $J$ the time condition $C>C_*$ gives success with high probability. As in BM §6 the final centered count is the combination of the initial centered maximum and minimum with respective nonnegative coefficients $(1-\delta/\theta)/2$ and $(1+\delta/\theta)/2$, up to $o_{\Pr}(L)$. The two upper bounds in (5) and (6) give $q\le F(C)L+o_{\Pr}(L)$, using the additional path for the upper bound in (5).

The total log likelihood through $N$ is bounded above by
$$
  \left((T-a)I(h)+
   \frac{G+O(1/J)}{2\theta}(I(\theta)+I(\delta))+o_{\Pr}(1)\right)L .
$$
Choosing $J$ sufficiently large in terms of the slacks and passing to fair mass proves (3).

The following examples have strict margins. The last column bounds $E$ from above.
$$
 \begin{array}{rrrr|rr}
 T&h&\theta&\delta&C&C_E\\\hline
 42.38&.0169&.375&.12&54.83&2.174\\
 42.57&.019&.32&.08&56.96&1.718\\
 43.66&.028&.208&0&64.56&1\\
 41.85&.00825&.01905&0&302.07&.1\\
 41.69&.00184&.003794&0&1411.10&.02\\
 41.68&.00093&.001898&0&2797.66&.01
 \end{array}
$$
All six satisfy (2) with margin exceeding $.000009$. These numerical inequalities follow by substitution, for instance using $\log x=2\sum_{j\ge0}r^{2j+1}/(2j+1)$ for $r=(x-1)/(x+1)$ through $j=100$ and a geometric bound on the remainder. The first has $C_*=54.82818879\ldots$ and $F(54.83)=28.97263700\ldots$, giving (1).

For another consequence take $D=\lfloor X^\lambda\rfloor$. In each row a bound $O(D^{-C_E})$ on the missed fraction $M_{X,q}(D)$ from PC §1 along any unbounded sequence would imply Collatz, whenever the permitted odd moduli satisfy $q\le X^\beta$ and
$$
                           0<\lambda<(1-\beta)/(C\log2).
$$
Indeed under any counterexample, PC (1) would give a lower bound $\gg D^{-E-\epsilon}$ with $E+\epsilon<C_E$. In particular a bound $O(X^{-\lambda/100})$ would suffice through $\lambda=.0005156(1-\beta)$ by the last line. These are sufficient conditions only.
