# Invariant averages on progressions and explicit Collatz coverage criteria

This note uses the shortcut map $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. Put $\alpha=\log_2 3$, $d=1-\alpha/2$ and write $\log$ for the natural logarithm. Time and odd counts refer to shortcut steps, with iteration continuing through 1. A function $f$ on the positive integers is invariant if $f(Tx)=f(x)$ for every $x$.

The [rotation argument](CollatzRotation.md) needs only the elementary estimate in §6 at $\beta=0.02$. Its proof uses the lists and record notation in §§1–2 and the coupling in §4. The stronger range in §1 and applications in §§5, 7 and 8 have additional inputs.

## 1. A uniform progression theorem

**Theorem 1.** Fix $0<\sigma<d/\alpha$. As $L\to\infty$, uniformly over integers $c\ge1$, $0\le g\le(d/\alpha-\sigma)\log_2 L$, $m=3^g$, and invariant $0\le f\le1$,
$$
 \frac1L\sum_{k=0}^{L-1}f(c+mk)
   =\frac1{mL}\sum_{i=0}^{mL-1} f(c+i)+o_\sigma(1).                  \tag{1}
$$
No distribution hypothesis on $f$ is required. The error has no effective rate here. In particular (1) applies to the indicator of the set of starts never reaching 1. The proof uses the arithmetic separation lemma from [the stride argument, Section 3](CollatzStrideBound.md), a consequence of the $p$-adic Subspace Theorem, and the elementary [fair pair estimate, Section 3](CollatzFairPairProof.md). It does not require modular inverse routing.

The argument compares two lists around the same random anchor. By the time their initial spread has contracted, both empirical distributions of odd counts approach the same Gaussian. We can then pair the two lists so that the count differences are small and use fresh binary digits to merge the matched paths. Mere Gaussianity of the count on a single random path would not justify this pairing.

For bounded $g$, compare $c+mk$ with $c+mk+e$ for each $0\le e<m$. Through $\lfloor(\log_2 L)/2\rfloor$ steps the binary residues of the anchor have total variation error $o(1)$ since $m$ is odd. The fair pair estimate gives equal endpoints and counts except on a fraction $o(1)$ of the indices $k$. Average over $e$. We may therefore assume $g\to\infty$ by passing to subsequences.

Choose small fixed $\delta,\xi>0$ with
$$
       (\alpha+\delta)/d+2\xi < 1/(d/\alpha-\sigma).
$$
Put $h=\lfloor\delta g\rfloor$, $B=2^h$, $W=\alpha g+h$,
$$
      t=\lfloor W/d\rfloor+\lceil g^{2/3}\rceil,\qquad
      n=t+\lceil \xi g\rceil.
$$
Thus $2^n/L=o(1)$ and $B/L=o(1)$. For each integer $k\ge0$ consider the two lists
$$
 \begin{array}{ll}
 Y_j=c+m(k+j), &0\le j<B,\\
 X_e=c+mk+e,   &0\le e<mB .
 \end{array}                                                     \tag{2}
$$
Here and below a list is sampled uniformly over its indices. Averaging each list over $0\le k<L$ changes the respective averages in (1) by at most $B/L$. Indeed each $j$ translates the $k$ interval by at most $B$ positions, and for the second list write $e=mj+r$ with $0\le r<m$.

For events determined by $k$ modulo $2^n$, we may take this residue uniform throughout the proof, with error $O(2^n/L)$ on returning to the original interval. Each path has independent fair parity bits through time $n$. For a given prefix of length $s$, changing $k$ by $2^s$ adds $m3^{q_s}$ to the endpoint, where $q_s$ is the odd count, and preserves the prefix. Thus, at every step, the next input parities of **all** paths flip together when the new bit of $k$ flips. We only transfer events determined by the prefix, never the values of $f$ themselves.

## 2. Counting words at a record

Write $Z_j=z+bj$ for either list at a fixed $k$, where $z=c+mk$ and $b=1$ or $m$. Its size is $M=mB/b$. Write $H_b=\log_2 M=W-\log_2 b$. On a path with input $Z_j$, put
$$
    u(s)=s-\alpha q_s,\qquad
    T^s(Z_j)=2^{-u(s)}Z_j+F_s,\qquad
    F_s=\tfrac12\sum_{r=1}^s e_r 2^{u(r)-u(s)},
$$
where $e_r$ indicates an odd input at step $r$. For $v>0$ let $s$ be the first time $u(s)\ge v$, and use $s=0$ for $v=0$. At that record, $v\le u(s)<v+1$, $q_s$ is determined by $s,v$, and $0\le F_s\le s/2$. The inequality on $u(s)$ follows from its upward increments of one. The count is unique because $\alpha>1$.

Fix $0<\eta<\delta/4$ and put $\ell=\lfloor\eta g\rfloor$. Fix $v$, a record time $s\le t$, and a prescribed next word of $\ell$ input parities. A word fixes one residue of $T^s(Z_j)$ modulo $2^\ell$ by the binary lifting property. The following bounds are fractions of **all** indices of the given list satisfying both the record time and that word. They hold for any $k$ and any fixed $\varepsilon>0$, for sufficiently large $g$.

* If $\log_2 b\le v\le W-\ell-1$, the fraction is $O(g2^{-\ell})$. Indeed the endpoints have the form $2^{-u(s)}z+S j+F_s$ with $S=b2^{-u(s)}\le1$ and $2^{W-v-1}<SM\le2^{W-v}$. Their span is $O(2^{W-v})$. Each endpoint has $O(g/S)$ preimages since $0\le F_s\le t/2$. The required residue contains $O(2^{W-v-\ell})$ possible endpoints, proving the claim.

* If $b=m$ and $0\le v\le\alpha g-\ell-1$, the fraction is $O(g2^{\varepsilon h-\ell})$. When $s+\ell\le h$ the fraction is at most $2^{-\ell}$ even without the record condition, by uniformity of the initial $s+\ell$ parities over $B$ indices. Otherwise put $R=g+q_s$, $N=s+\ell$. Then
$$
 h<N=\alpha q_s+u(s)+\ell\le\alpha R,\qquad h\ge\rho R
$$
for a fixed $\rho>0$ since $R\le g+t$. The separation lemma gives
$$
 \|a3^R/2^N\|>2^{-(1+\varepsilon)h}\qquad(1\le a\le2^h).
$$
The prescribed endpoint residue and the bound on $F_s$ place all $3^R j/2^N$ modulo one in an arc of length at most $O(g2^{-\ell})$. Counting separated points gives at most $1+O(g2^{(1+\varepsilon)h-\ell})$ indices. Divide by $B$ and use $\ell<h$.

We will discard short ranges of record depths near $\alpha g$ and $W$, so the gap between these two estimates is harmless.

## 3. Empirical Gaussian counts

For either list, write $A_r(j)=2e_r(j)-1$ for the sign at step $r$ of path $j$. Pick two list indices $J,J'$ independently and uniformly with replacement, independently of $k$. We claim that
$$
              \frac1t\sum_{r=1}^t A_r(J)A_r(J')
                    \ \longrightarrow\ 0
                \quad\text{in probability}.                        \tag{3}
$$
The proof uses independence of sampling the indices at fixed $k$. Their trajectories share the binary digits of $k$.

Partition the steps into full intervals $(i\ell,(i+1)\ell]$ and a remainder of length less than $\ell$. Use the depth $v_i=d i\ell$ and keep only intervals with
$$
     v_i\le W-\ell-1,\qquad
     v_i\notin(\alpha g-\ell-1,\alpha g).
$$
At most $O(\ell+g^{2/3}+1)$ steps are omitted, with an absolute implied constant. This follows by dividing the excluded depth lengths by $d$ and allowing one interval at each boundary. For fixed $\eta$ there are $O_\eta(1)$ intervals.

With probability $1-o(1)$, for both sampled paths, $|u(s)-ds|\le g^{2/3}$ at every $0\le s\le t$ by the fair binomial tail and the union bound. In each kept interval the first crossing $s_i$ of $v_i$ exists and satisfies
$$
        |s_i-i\ell|\le g^{2/3}/d+2.
$$
Indeed $u(s)<v_i$ sufficiently far to the left, and $u(s)\ge v_i$ sufficiently far to the right. The right comparison time is at most $t$ for large $g$ since $v_i\le W-\ell-1$. If necessary, the words starting at these record times can extend past $t$ by $O(g^{2/3})$ steps. They are still within the $n$ available bits. Do not condition on this concentration event when counting words.

Fix a kept interval and a possible pair of crossing times $s,s'\le t$ within the stated errors. Intersect the two step ranges $(s,s+\ell]$, $(s',s'+\ell]$ with $(i\ell,(i+1)\ell]$. This common overlap omits $O(g^{2/3})$ steps from the nominal interval. For two independent uniformly sampled binary words of length $\ell$ the products of signs on the overlap, in their actual time alignment, are independent fair signs. For any fixed $\tau>0$, at most
$$
      2^{2\ell}\cdot 2\exp(-\tau^2\ell/2)
$$
ordered word pairs have absolute sum on the overlap exceeding $\tau\ell$. For the actual indices, at fixed $k$, each prescribed pair of crossing times and words has probability at most $O(g^2 2^{2\varepsilon h-2\ell})$ by Section 2 and independent sampling of the two indices. Thus the exceptional probability is
$$
                 O(g^2 2^{2\varepsilon h} \exp(-\tau^2\ell/2)).
$$
Choose $\varepsilon$ with $2\varepsilon\delta\log 2<\tau^2\eta/4$. The bound vanishes exponentially in $g$, even after summing over $O(t^2)$ crossing-time pairs and the kept intervals. Returning to the concentration event and adding the omitted steps shows the absolute average in (3) is at most $\tau+O(\eta)+o(1)$ with probability tending to one. Take $g\to\infty$ first for fixed $\eta,\tau$, then let $\eta,\tau$ tend to zero. This proves (3).

Reveal $J,J'$ at time zero and then the bits of $k$ in increasing order. The two signs at each step have conditional mean zero and their product is determined by the previous prefix. Thus (3) is exactly the off-diagonal conditional covariance estimate needed to obtain
$$
      t^{-1/2}\sum_{r=1}^t (A_r(J),A_r(J'))
                 \ \Rightarrow\ \mathcal N(0,I_2).
$$
For details, for any fixed real $a,b'$ put $U_r=(a A_r(J)+b'A_r(J'))/\sqrt t$ and $v_r=\mathbb E(U_r^2\mid\mathcal F_{r-1})$. Then $\sum v_r\to a^2+(b')^2$ in probability, with a uniform bound. The conditional multiplier of $\exp(i\sum_{r\le s}U_r+\tfrac12\sum_{r\le s}v_r)$ has mean $1+O_{a,b'}(t^{-3/2})$ by Taylor expansion. This process has bounded magnitude, so its terminal expectation tends to 1. Removing the bounded variance factor gives the Gaussian characteristic function, proving the assertion.

Consequently, for each fixed interval $I$ the fraction of either list having $(2q_t-t)/\sqrt t\in I$ converges in probability over $k\bmod 2^t$ to the standard normal mass of $I$. Its first moment tends to that mass by the single-path binomial law. Its second moment tends to the square by the joint limit just proved.

## 4. Matching and fusion

Call an index good if $u(t)\ge W$ and $F_t\le g^{1/2}$. For each list the expected bad fraction is $o(1)$. The depth assertion follows from $dt-W\ge d g^{2/3}-O(1)$ and the binomial tail. For the intercept use $F_{s+1}=(3^{e_{s+1}} F_s+e_{s+1})/2$ and $\mathbb E\sqrt{F_{s+1}}\le\chi\mathbb E\sqrt{F_s}+1$ with $\chi=(1/\sqrt2+\sqrt{3/2})/2<1$.

Fix $0<\zeta<1$. Partition a bounded central interval of standard normal mass at least $1-\zeta$ into finitely many bins of length at most $\zeta$. Given $k\bmod 2^t$, couple the two uniform list measures by matching as much good mass within each bin as possible, then coupling the remainders arbitrarily. For example, split proportional mass in each bin up to the smaller of its two good masses, and use product measures within each matched bin. By Section 3 the expected unmatched mass is at most $\zeta+o(1)$. The coupling depends only on the first $t$ bits, and has the correct marginal distributions for every prefix.

For a matched pair, the count gap $a$ is at most $\zeta\sqrt t/2$. Order the endpoints as $x,3^a x+c'$ with $x$ on the lower-count path. Because $a$ is the gap,
$$
        |c'|/3^a\le 2^{-u_{\rm lower}(t)}mB+2g^{1/2}
                    \le 1+2g^{1/2}.
$$
Indeed the lower-count slope times the distance of the starts bounds the initial-value contribution; the remaining terms are the two intercepts. The integer $c'$ is fixed on this prefix because the common new suffix cancels. Given the prefix and the pair, the remaining bits of $k$ are fair and their coefficient on each current path is odd. By [the pair bound (3)](CollatzFairPairProof.md), the chance of failure to attain equal endpoints and counts in the next $n-t$ steps is at most
$$
      C\frac{1+a+\sqrt{|c'|/3^a}}{\sqrt{n-t}}
                      \le C_\sigma\zeta+o(1),
$$
taking $\delta,\xi$ to depend only on $\sigma$. Hence the probability of unequal endpoints or counts at $n$ is at most $(1+C_\sigma)\zeta+o(1)$. The coupling and this event use only the residue of $k$ modulo $2^n$. Their probabilities on $0\le k<L$ incur at most $O(2^n/L)$ additional error. Every fused pair has identical invariant function values on the **actual** integer inputs. Since both marginals are uniform for every $k$, taking $\zeta$ to zero proves (1).

## 5. Binary prefixes and coverage

Let $F$ be an invariant set with lower density $\rho>0$. Put $J=\log_2 X$, where $X$ is an integer. Write a binary class through $X$ as $r+2^N k$ for $1\le r\le 2^N$ and $0\le k<L=X/2^N+O(1)$. Its image after $N$ steps is $c+3^g k$, $c=T^N(r)$, with $g$ the prefix odd count. We have $1\le c\le 2\cdot 3^g$ by the affine formula. In fact dividing the affine expression by $3^g$ bounds its input term by one and its intercept term by $\sum_{i=1}^N 2^{i-1-N}<1$.

For any fixed $\kappa>0$, on each prefix satisfying
$$
                 \alpha g\le d(J-N)-\kappa J,                    \tag{4}
$$
Theorem 1 shows that the proportion of the class belonging to $F$ is at least $\rho-o(1)$, uniformly. Indeed $J-N\gg_\kappa J$, $\log_2 L=J-N+o(1)$ and (4) gives a fixed margin in the hypothesis of (1). The consecutive average there is at least $\rho-o(1)$ since $c/(3^g L)\le2/L$. If $F$ has a natural density the conditional proportion equals that density plus $o(1)$.

For example, all prefixes of length $N\le (d/(d+\alpha)-\varepsilon)J$ satisfy this condition for any fixed $\varepsilon>0$. For $N\le(d-\varepsilon)J$, all but an exponentially small fraction of prefixes satisfy it, by the binomial law of $g$. This permits conditioning on very rare binary events. No division of an unconditional $o(1)$ by the event probability is needed.

Let $M_X(D)$ be the proportion of $1\le n\le X$ for which every one of $n,\ldots,n+D-1$ fails to reach 1. Assume a counterexample exists, so the set of failures is invariant and has positive lower density $\rho$ by [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf). Let $T_D$ be the first shortcut time when both values and odd counts agree throughout the block. The event $T_D\le N$ is a binary prefix event. On such a prefix, all members of the block have the anchor's fate. Thus for any prefix event $E$ contained in $\{T_D\le N\}$ and satisfying (4),
$$
                     M_X(D)\ge(\rho-o(1))\Pr(E),                  \tag{5}
$$
where probability is uniform modulo $2^N$. Each class has $(1+o(1))X/2^N$ anchors uniformly under (4).

**A direct polynomial-width bound.** Put $u=\log D$. For any fixed
$$
   0<\lambda_0<\frac{d}{(62+2\alpha)\log 2}=0.004593933\ldots,
$$
and $D\to\infty$ with $D\le X^{\lambda_0}$, one has
$$
                    M_X(D)\ge(\rho-o(1))D^{-3.66}.                \tag{6}
$$
Use $N=\lceil62u\rceil$ and the [directed merger estimate (1)](CollatzDirectedMerger.md), which gives $\Pr(T_D\le N,\ g\le33u)\ge D^{-3.66}$. The event satisfies (4) since $62d+33\alpha=62+2\alpha$. The same reasoning applies to blocks consisting entirely of members of any invariant set of positive lower density.

**A quadratic exponent at smaller widths.** Fix $0<\varepsilon<d$ and set
$$
 N=\lfloor(d-\varepsilon)J-10\alpha u\rfloor,\qquad
 R=\max(\sqrt N,u).
$$
For $N\ge150R$ and $N\to\infty$,
$$
                M_X(D)\ge \frac{\rho}{125}\exp(-190 R^2/N)        \tag{7}
$$
for all sufficiently large $X$. Indeed [the longer-horizon merger bound (4)](CollatzDirectedMerger.md) gives probability at least $10^{-2}\exp(-190 R^2/N)$. Discard $g>N/2+10R$ at cost at most $\exp(-200R^2/N)$ by the binomial tail. Since $R^2/N\ge1$, at least $0.009\exp(-190R^2/N)$ remains. All retained prefixes satisfy (4) with $\kappa=\varepsilon/2$ for large $X$, since
$$
        \alpha g+dN\le N+10\alpha R
          \le(d-\varepsilon)J+10\alpha\sqrt N .
$$
Equation (5) now gives (7).

In particular, choose $\varepsilon=10^{-4}$. Estimate (7) holds for every $2\le D\le X^{0.0018}$ for large $X$, since $(d-\varepsilon)/((150+10\alpha)\log 2)>0.0018$. For fixed $0<\lambda\le0.0018$ and $D=\lfloor X^\lambda\rfloor$ this gives
$$
 M_X(D)\ \gg\ \rho X^{-C(\lambda)\lambda^2},\qquad
 C(\lambda)=\frac{190\log 2}{d-10^{-4}-10\alpha\lambda\log 2}<702 .
$$
The floor in $N$ changes the exponent of the exponential in (7) by $O(1)$. Moreover $C(\lambda)\lambda<0.01$ for $0<\lambda\le0.0000157$. Hence an upper bound $M_X(\lfloor X^\lambda\rfloor)=O(X^{-\lambda/100})$ for **any one fixed** $\lambda$ in this explicit latter range along an unbounded sequence would imply Collatz.

For $\log D=o(\log X)$ with $A_X=\log D/\sqrt{\log X}\to\infty$, first use (7) for fixed $\varepsilon$, then let $\varepsilon$ decrease to zero. The resulting bound under a counterexample is
$$
    \limsup_{X\to\infty}\frac{-\log M_X(D)}{A_X^2}
                  \le\frac{190\log 2}{d}=634.63164\ldots .        \tag{8}
$$
For bounded $A_X$, (7) gives a positive lower bound independent of $X$. These deductions give explicit sufficient conditions on coverage, and leave the actual upper estimates for missed blocks open.

## 6. A quantitative elementary progression estimate

**Theorem 2.** Fix $0<\beta<d^2/(\alpha(1+d))$. For $K=\log_2 L$ sufficiently large, $0\le g\le\beta K$, $m=3^g$ and $c\ge1$, the discrepancy in (1) is
$$
                          O_\beta(K^{-1/4}\log K).                \tag{9}
$$
The same bound holds in total variation for the distributions of the first-hit time of 1, including $\infty$, under either the ordinary or shortcut clock. In particular one can take $\beta=0.02$. This argument needs neither the Subspace Theorem nor a central limit theorem. It uses only binary lifting, elementary concentration, the fair pair bound and estimates for simple symmetric walks.

Choose fixed $b$ with $\alpha\beta/d<b<d-\alpha\beta$, for example $b=0.16$ at $\beta=0.02$. Use
$$
 h=\lfloor bK\rfloor,\quad B=2^h,\quad W=h+\alpha g,\quad
 Q=\lceil10\sqrt{K\log K}\rceil,\quad
 t=\lceil(W+2Q)/d\rceil .
$$
Choose $n=\lfloor b'K\rfloor$ for any fixed $(b+\alpha\beta)/d<b'<1$. Then $t\asymp_\beta K$, $n-t\gg_\beta K$, $2^n/L+B/L$ is exponentially small in $K$, and $dh\ge\alpha g$ for large $K$. The constants here use $b,b'$ chosen as functions of $\beta$. Use the two lists (2) and sample $k$ uniformly modulo $2^n$ as before.

### 6.1. The number of mixed steps

In either list sample $J,J'$ independently with replacement and independently of $k$. Write
$$
 M_t=\#\{1\le r\le t:\ e_r(J)\ne e_r(J')\}.
$$
We show that with probability $1-O_\beta(K^{-8})$,
$$
                       |M_t-t/2|\ll_\beta Q\log K.                 \tag{10}
$$

Use the first $h$ steps as one segment. At every fixed $k$, both lists have uniform length-$h$ words across their indices, because their strides are odd and their sizes are multiples of $2^h$. Thus the pair of words is uniform and independent. The sum of sign products on these steps has absolute value at most $Q$ except with probability at most $2\exp(-Q^2/(2h))$.

Starting at nominal time $r=h$, put $V=W-dr$. While $V>10Q$ use a nominal segment $(r,r+\ell]$ of length $\ell=\lfloor V\rfloor-1$ and then increase $r$ by $\ell$. The new $V$ lies between $(1-d)V$ and $(1-d/2)V$ for large $K$, so there are $O(\log K)$ segments. At termination $t-r=O(Q)$.

At each such nominal time $r$ take the first crossing of $v=dr$ separately on each sampled path. For either path the probability that some $s\le t$ has $|u(s)-ds|>Q$ is at most $2t\exp(-2Q^2/(\alpha^2 t))$ by the binomial tail. Thus except with probability $O(K^{-8})$ each crossing exists within $Q/d+2$ steps of its nominal time. This uses $W-dr>10Q$ and $dt\ge W+2Q$.

For fixed $k$, a prescribed crossing time $s\le t$ and a prescribed length-$\ell$ word immediately following it, the fraction of list indices satisfying both is $O(K2^{-\ell})$. Indeed $v\ge dh\ge\alpha g$ so the contracted-stride estimate of Section 2 applies to both lists, replacing its time bound by $t=O(K)$ and using $W-v=V\ge\ell+1$. In detail the endpoint span is $O(2^V)$ and the fiber size is $O(K/S)$ for slope times stride $S\le1$, where $SM>2^{V-1}$ and $M$ is the list size. The residue corresponding to the word meets at most $O(2^{V-\ell})$ endpoints.

Fix two crossing times in the indicated ranges. The common overlap of the two actual word ranges with the nominal segment omits $O(Q)$ of its steps. For two independent uniform words the probability that the absolute sum of aligned sign products on this overlap exceeds $Q$ is at most $2\exp(-Q^2/(2\ell))$. The actual probability at fixed $k$, **including** the two specified crossing times, is at most $O(K^2)$ times this bound by the preceding word count. Sum over at most $(t+1)^2$ pairs of times and $O(\log K)$ segments. Since $\ell\le K$, the total error is $O_\beta(K^{-8})$. These counts are unconditional on the good crossing locations. On the resulting event every nominal segment has sign-product sum $O(Q)$, counting omitted steps by their number. Including the first and final pieces gives (10).

### 6.2. From mixed steps to an empirical distribution estimate

Let $F_k(v)$ be the fraction of a given list with $q_t\le v$, and $F(v)$ the binomial $(t,1/2)$ distribution function. For each integer $v$, $\mathbb E F_k(v)=F(v)$. Let $U,V$ be independent binomial $(t,1/2)$ variables, and let $U',V'$ be the counts of $J,J'$ from one list at the shared $k$. Then
$$
 2\mathbb E\sum_{v=0}^{t-1}(F_k(v)-F(v))^2
                  =\mathbb E|U-V|-\mathbb E|U'-V'|.              \tag{11}
$$
Indeed for two independent draws from any distribution with distribution function $G$ on $\{0,\ldots,t\}$ the mean absolute difference is $2\sum_v G(v)(1-G(v))$, by counting the thresholds lying between the draws. Apply this once conditionally on $k$ and once to the binomial law.

At each step the decision to be mixed is known before the new bit of $k$. At mixed steps the difference of counts increments by a fresh fair sign. Thus $U'-V'=S_{M_t}$ for a simple symmetric walk $S$. Here $M_t$ is a bounded stopping time in a suitable filtration. To see this explicitly, reveal $J,J'$ and an independent stream of bits for all nonmixed steps at time zero. Use the successive walk signs for the mixed steps, choosing the bit that yields the prescribed sign. At any step the bit used is conditionally fair given the preceding choices in the actual simulation. From the first $j$ walk signs and the nonmixed stream one can decide whether more than $j$ mixed steps are needed by time $t$, proving the stopping-time assertion. This construction also applies when $J=J'$.

Choose $D_0=C_\beta Q\log K$ large enough for (10), and $s_-=\lfloor t/2-D_0\rfloor$, $s_+=\lceil t/2+D_0\rceil$. These are in $[t/3,2t/3]$ for large $K$. Since $|S_j|$ is a submartingale, stopping at $M_t\vee s_-$ yields
$$
 \mathbb E|U'-V'|\ge \mathbb E|S_{s_-}|-t\Pr(M_t<s_-).
$$
For the two independent binomial counts, the number of mixed steps is binomial $(t,1/2)$ and independent of the mixed signs. Hence
$$
 \mathbb E|U-V|\le \mathbb E|S_{s_+}|+O(tK^{-8})
$$
by the binomial tail and monotonicity of $\mathbb E|S_j|$. Finally $\mathbb E|S_{j+1}|-\mathbb E|S_j|=\Pr(S_j=0)=O((j+1)^{-1/2})$, by conditioning on $S_j$ and the central binomial bound. Thus (11) gives
$$
          \mathbb E\sum_v (F_k(v)-F(v))^2
                  \ll_\beta D_0/\sqrt t\ll_\beta (\log K)^{3/2}.
$$
On $|v-t/2|\le Q$ use Cauchy–Schwarz, and outside it bound the expected absolute discrepancy by twice the corresponding binomial tail. We obtain
$$
              \mathbb E\sum_v |F_k(v)-F(v)|
                 \ll_\beta \sqrt Q\,(\log K)^{3/4}
                 \ll_\beta K^{1/4}\log K.                        \tag{12}
$$

### 6.3. Exact matching of equal quantiles

Sort each list by count at time $t$, breaking ties by index, and choose the same uniform quantile in both lists. This couples the two uniform measures for every fixed $k\bmod 2^t$. At each integer threshold $v$ the probability of the two counts straddling $v$ is exactly the absolute difference of the two empirical distribution functions there. Summing and using (12) twice shows the expected count gap $a$ is $O_\beta(K^{1/4}\log K)$.

With probability $1-O(K^{-8})$ both matched depths at $t$ exceed $W$, by $dt\ge W+2Q$, the binomial bound and the uniform marginals. The expected square roots of the intercepts are bounded by the contraction in Section 4, also by the uniform marginals. On the good depth event the normalized offset has square root at most $1+\sqrt{F_t(X_e)}+\sqrt{F_t(Y_j)}$, by the same cancellation as in Section 4. Apply the fair pair bound for $n-t\gg_\beta K$ further steps conditional on the matching prefix. The total failure probability is
$$
      O_\beta\!\left(K^{-8}+\frac{1+K^{1/4}\log K}{\sqrt K}\right)
                   =O_\beta(K^{-1/4}\log K).
$$
The averaging and period errors are exponentially small. This proves (9).

For the clock claim, among the actual $0\le k<L$ discard $k\le2^n$ at an additional cost $O(2^n/L)$. Every start in either list then exceeds $2^n$. Each shortcut step decreases its input by at most a factor two, so all paths remain above 1 through step $n$. The intermediate ordinary state in an odd branch also exceeds 1. A balanced merger therefore makes both first-hit times exactly equal, with $\infty$ allowed. The same coupling proves the total variation bound. This last argument also gives the qualitative clock version of Theorem 1.

## 7. Sharper critical and intermediate bounds with the critical-law input

If one additionally uses [the critical fusion law, (2), (3), (11)](CollatzCriticalLaw.md), the preceding transfer improves the numerical coefficient in (8). Write $\Gamma=3.651466\ldots$ for the constant there. Take $N=\lfloor(d-\varepsilon)J\rfloor$ with fixed $0<\varepsilon<d$, and discard $g>N/2+\varepsilon J/(2\alpha)$. The binomial tail costs $\exp(-\Omega_\varepsilon(J))$ and all retained prefixes satisfy (4). In the critical and intermediate ranges below the discarded fraction is negligible relative to the merger probability, by the cited critical law.

For $\log D/\sqrt{\log X}\to A\ge0$, we have $(\log_2 D)/\sqrt N\to A/\sqrt{(d-\varepsilon)\log 2}$. Apply the critical-law lower bound in (3) there, then (5) here, and finally send $\varepsilon$ down to zero. Under a counterexample this gives
$$
        \liminf M_X(D)\ge
        \rho\,\operatorname{erfc}\!\left(\frac{\Gamma A}{\sqrt{d\log 2}}\right).
$$
If $A_X=\log D/\sqrt{\log X}\to\infty$ and $\log D=o(\log X)$, the moderate-deviation estimate (11) there gives the sharper form of (8),
$$
       \limsup \frac{-\log M_X(D)}{A_X^2}
                      \le\frac{\Gamma^2}{d\log 2}=92.694039\ldots .
$$
The relative comparison of the discarded mass with the merger probability follows since $A_X^2=o(J)$. These estimates add the stationary classification input used in the critical-law proof.

## 8. Conditional clocks and synchronized first visits in any Gaussian band

Let $\tau$ be the ordinary first-hit time of 1, taking value $\infty$ on failure, and let $h_1>0$ be the natural density of its basin. Assume the global fixed-target Gaussian law as in [the local clock note](CollatzLocalClock.md), with
$$
       \mu=\frac{3}{\log(4/3)},\qquad
       v=\frac{2(\log6)^2}{(\log(4/3))^3}.
$$
Thus, among the first $Y$ integers, the fraction reaching 1 by $\mu\log Y+z\sqrt{v\log Y}$ tends to $h_1\Phi(z)$ for each fixed real $z$. The convergence is uniform in $z$ by monotonicity and continuity, including the two tails by the density assertion.

For every binary class of Section 5 satisfying (4), put $Y=3^g L$. Then uniformly in the prefix and real $z$ the conditional fraction with
$$
          \tau\le N+g+\mu\log Y+z\sqrt{v\log Y}
$$
equals $h_1\Phi(z)+o(1)$. Indeed $k\ge2$ excludes any first visit through time $N$. The remaining time is the clock of $c+3^g k$, and Theorem 1 with its clock extension identifies this law up to $o(1)$ total variation with the law on $[c,c+Y)$. Replacing that interval by $[1,Y]$ incurs only $O(1/L)$ error.

As a consequence, fix any $A>0$ and $z_1<z_2$. For $D=\lfloor\exp(A\sqrt{\log X})\rfloor$, a positive fraction of all anchors through $X$ have **every member** of the block make its **first** visit to 1 at exactly the same ordinary time in
$$
       [\,\mu\log X+z_1\sqrt{v\log X},\
          \mu\log X+z_2\sqrt{v\log X}\,].
$$
Indeed take $N=\lfloor0.03\,J\rfloor$. The longer-horizon merger estimate gives a fixed positive lower bound for the fraction of fused binary prefixes, depending on $A$. Remove $|g-N/2|>B\sqrt J$ for a sufficiently large constant $B=B(A)$, at cost less than half of this bound by the binomial tail. All retained classes satisfy (4), and even $g\le0.02\log_2 L$ eventually, so Theorem 2 suffices here. We have
$$
 \begin{aligned}
 \log Y&=\log X-N\log2+g\log3+o(1),\\
 N+g+\mu\log Y-\mu\log X
       &=(1+\mu\log3)(g-N/2)+o(1).
 \end{aligned}
$$
Thus $\log Y\asymp\log X$ and the clock band in the conditional normalization has endpoints in a fixed compact interval and length bounded away from zero. Its Gaussian mass has a uniform positive lower bound. On each fused prefix discard $k<2$ so that no member of the block has an earlier visit. For the remaining $k$ the common count and endpoint ensure the clock agreement, proving the claim. This argument needs no restriction making $A$ small in terms of the band mass. The fraction may be very small for large $A$. The same proof works in shortcut time with $\mu=2/\log(4/3)$, $v=2(\log3)^2/(\log(4/3))^3$ and elapsed time $N$ in place of $N+g$.
