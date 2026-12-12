# The exact inverse cost and entropy of Collatz paths

[Finite proof of the uniform slope](CollatzFiniteSlope.md) · [Transfer to every root](CollatzCarryTransfer.md) · [Critical windows](CollatzOverview.md) · [Integer checks](../checks/results/carries.txt)

Let $U=\mathbb Z_3^\times$ be the ternary units. The positive integer $e$ is a legal inverse step at $x\in U$ when
$$
                    I_e(x)=(2^e x-1)/3\in U .
$$
It costs $e$ shortcuts, consisting of $e-1$ inverse halvings and one inverse odd step. Every root has a legal choice among $1,\ldots,4$. Indeed the two choices of correct parity give prospective children $y,4y+1$, at most one of which is divisible by three.

**Theorem 1.** Let $a_*>1$ be the unique root
$$
       a_*\log a_*-(a_*-1)\log(a_*-1)=\log 3 .
$$
All unsubscripted logarithms are natural. Write $m_n(x)$ for the minimum cost of $n$ successive legal steps. Then
$$
 \lim_n \frac{\max_{x\in U}m_n(x)}n=a_*=1.6417941207724803\ldots,
 \qquad \lim_n\frac{m_n(x)}n=a_*\quad\text{for Haar-almost every }x .
$$
The optimal inverse odd frequency for Haar-almost every unit is
$$
                      \Theta_\infty=1/a_*=0.6090897679238186\ldots.
$$
In particular the cost $\kappa$ in the [early range theorem](CollatzEarlyRange.md) is exactly $a_*$. The corresponding critical-width multiplier $1/(\kappa-\log_2 3)$ is $17.5958383571840444\ldots$. Haar measure here samples the first unit trit uniformly from one and two, followed by independent uniform trits. Individual integers have measure zero. The maximum over roots in the first assertion is therefore an important extra conclusion. Exceptional roots may have cheaper paths.

**Theorem 2.** For a cap $M\ge26$ or $M=\infty$, restrict the moves to $e\le M$. Define
$$
 \begin{aligned}
 a_M &= \lim_n \frac1n\max_x\min_w A(w),&
 b_M &= \lim_n \frac1n\min_x\max_w A(w),\\
 Z_{M,n}(x,v)&=\sum_w\exp(v A(w)),&
 P_M(v)&=\lim_n \frac1n\min_x\log Z_{M,n}(x,v),\\
 H_M(a)&=\inf_v (P_M(v)-va).
 \end{aligned}
$$
Here $w$ ranges over legal words of length $n$ at $x$, and $A(w)$ is the sum of their exponents. Use all real $v$ at finite cap. Take $b_\infty=\infty$ and $v<0$ without a cap. These functions of the starting point are constant on unit cylinders modulo $3^{n+1}$. Concatenation gives the limits by subadditivity for $a_M$ and superadditivity for $b_M,P_M$.

Let $h_M(a)$ be the maximum entropy of a distribution of mean $a$ on $\{1,\ldots,M\}$, using all positive integers at infinite cap. The interval $[a_M,b_M]$ consists exactly of the means for which $h_M(a)\ge\log3$, and
$$
 H_M(a)=h_M(a)-\log3\quad(a_M\le a\le b_M),\qquad
 H_M(a)=-\infty\quad(a\notin[a_M,b_M]).
$$
The [cap-six extension](CollatzCapEntropy.md) proves Theorem 2 for **every finite cap $M\ge6$** by a second choice of blocks, and explains the obstruction at caps four and five. Only finite $a$ are considered. In particular
$$
 h_\infty(a)=h(a)=a\log a-(a-1)\log(a-1),\quad
 \Delta(a)=h(a)-\log3,\quad a_\infty=a_* .
$$
Use $0\log 0=0$. The derivative $h'(a)=\log(a/(a-1))$ is positive and $h(a)$ grows without bound. This also gives the uniqueness of $a_*$.

## Strategy and sources

The word count in [Leen, §9](https://doi.org/10.5281/zenodo.23268829) gives the entropy ceiling. [Weaver, paper 127](https://rstation.ai/problems/collatz/papers/127/v1) develops the stationary branch laws, transfer to supplied roots and finite-window interpretation. [Paper 229, §2](https://rstation.ai/problems/collatz/papers/229/v1) treats the worst-root cost. The [finite window checks](CollatzInverseWindow.md) and [strict improvement](CollatzStrictGain.md) supply earlier lower bounds on the frequency.

Our argument constructs a random legal inverse path whose root has exactly a Haar marginal on one unit class. Extra randomness lets us correct its ternary digits, and the stationary carry lemma below makes those corrections sparse. Section 7 proves the typical-root assertion directly. Sections 8–9 use a [separate transfer proof](CollatzCarryTransfer.md), which uses only §§1–4 here. This avoids any assumption of absolute continuity for a tilted geometric law. None of the inverse statements implies that every forward orbit reaches 1.

The proof uses standard conditional probability on compact metrizable spaces, martingale laws of large numbers and finite-alphabet Shannon entropy in nats. For a discrete variable $W$, $H(W)=-\sum p_w\log p_w$. With random conditioning data, the conditional law is itself random. We write $H(p)$ for the entropy of a particular probability vector and $H(W\mid V)$ for the expectation of this entropy given the data $V$ and then averaged over $V$.

## 1. A carry process

Fix a power $q=3^L$, $L\ge1$. There is a finite set of actions $i$. Action $i$ has an integer $A_i\ge1$ and a noise law $\mu_i$ on a finite set of elements $B\in 2^{-A_i}\mathbb Z\subset\mathbb Z_3$. Assume
$$
               q<2^{A_i},\qquad
               H(\mu_i)>\log q+\log m
                    \quad\text{for every }i,                       \tag{1}
$$
where $m$ is the number of actions. We also assume the following elementary injectivity property. For any fixed action sequence $i_0,\ldots,i_{r-1}$, let $S_j=\sum_{t<j}A_{i_t}$. Then
$$
                        F=\sum_{j<r} q^j 2^{-S_j} B_j               \tag{2}
$$
determines the entire noise sequence among $B_j\in\operatorname{supp}\mu_{i_j}$.

The state $\lambda$ is a probability on $\mathbb Z_3$, giving the law of a hidden variable $Z$. Choose the action with probabilities depending continuously on $\lambda$ in the weak topology. The choice is conditionally independent of $Z$. Draw $B$ with the corresponding law independently of $Z$. Observe the action and
$$
              C=(Z+B)\bmod q,\qquad Z'=2^{A_i}(Z+B-C)/q,
$$
using representatives from $0$ through $q-1$. The new state $\lambda'$ is the conditional law of $Z'$ given $\lambda,i,C$.

**Carry lemma.** For every stationary law of this chain on probability measures, $\lambda\bmod q$ is uniform almost surely.

The kernel on the compact space of probability measures is Feller. Indeed probabilities of observations depend continuously on $\lambda$ by clopenness of residue classes. At a positive-probability observation the updated measure depends continuously on $\lambda$ by the defining conditional integral. An observation of probability tending to zero contributes a vanishing term to the expectation of a bounded continuous function. Thus stationary laws exist and subsequential weak limits of expected empirical measures are stationary by telescoping.

## 2. A stationary limit for high digit biases

Start with any stationary law and lift it to a stationary process of pairs $(\lambda_j,Z_j)$, indexed by all integers. Given the current pair use the indicated update with fresh independent randomness. The measure obtained by sampling $\lambda$ from its stationary law and $Z$ from $\lambda$ is invariant by the definition of the posterior. This gives the two-sided stationary Markov process by consistent finite-dimensional distributions. Write $\mathcal F_0$ for its past through $(\lambda_0,Z_0)$, including the observations and draws at strictly negative indices.

For $h\ge0,k\ge1$ write $P_{j,h,k}$ for the law under $\lambda_j$ of the $k$ base-$q$ digits beginning at position $h$, conditional on the lower $h$ digits of the actual $Z_j$. Positions start at zero. For any probability vector $p$ define
$$
          b(p)=\sum_x (p(x)-1/|\mathrm{alphabet}|)^2 .
$$
Set $D_{j,h}=b(P_{j,h,1})$ and $d_h=\mathbb E D_{0,h}$.

For every $r\ge1$ and $h\ge r$, condition on $\lambda_0,Z_0\bmod q^h$ and all actions and noises through time $r-1$. This determines all observations up to that time, $\lambda_r$ and $Z_r\bmod q^{h-r}$. Indeed
$$
      Z_r=2^{S_r}q^{-r}
           \left(Z_0+F-\sum_{j<r} q^j2^{-S_j} C_j\right).          \tag{3}
$$
The actions and noises, given $\lambda_0,Z_0\bmod q^h$, reveal nothing further about $Z_0$ because all choices use only prior observations and fresh randomness. Thus the conditional law of the $k$ digits of $Z_r$ beginning at $h-r$ is a permutation of $P_{0,h,k}$ by an affine unit map. Conditioning only on $\lambda_r,Z_r\bmod q^{h-r}$ averages these vectors to $P_{r,h-r,k}$.

For one digit the projection identity for squared Euclidean norm gives
$$
 \mathbb E |D_{0,h}-D_{r,h-r}|^2
             \le 4(d_h-d_{h-r}),\qquad d_h\ge d_{h-r}.              \tag{4}
$$
In fact the mean squared distance of the two vectors, after applying the permutation to the first, is $d_h-d_{h-r}$, and $b$ is 2-Lipschitz on probability vectors. Thus $d_h$ has a limit, and for each integer $t$ the variables $D_{t-h,h}$ are Cauchy in $L^2$ as $h\to\infty$, by stationarity and (4). Let
$$
                            D_t^*=\lim_{h\to\infty}D_{t-h,h}.
$$
These limits form a stationary sequence of nonnegative variables. Each is measurable in the completed $\mathcal F_0$, since the approximants are for sufficiently large $h$. Also
$$
                \mathbb E |D_{0,h}-D_h^*|\longrightarrow0.         \tag{5}
$$
For each fixed $k$, the expectations $e_{h,k}=\mathbb E H(P_{0,h,k})$ are nonincreasing in $h$ by the same conditioning and concavity, and have limits.

## 3. Entropy from the fresh noises

Choose $c>1$ so large that $q^c>2^{\max A_i}$. For all sufficiently large $r$, the first $\lceil cr\rceil$ digits of $F$ determine its rational value given the actions. Indeed $2^{S_r} F$ is an integer of absolute value at most a fixed constant times $2^{S_r}$ since $q2^{-A_i}<1$ for all actions. The interval of possible integers is shorter than $q^{\lceil cr\rceil}$.

Let $\mathcal B$ record $\lambda_0,Z_0\bmod q^r$ and the $r$ actions, and for $h\ge r$ let $Q_{h,k}$ be the conditional law of the $k$ digits of $F$ beginning at $h$ given $\mathcal B,F\bmod q^h$. Put $U_h=H(Q_{h,1})$. For every event $E\in\mathcal F_0$,
$$
          \sum_{h=r}^{\lceil cr\rceil-1}
               \mathbb E[1_E U_h]\ \ge\ \gamma r\,\Pr(E),
       \qquad \gamma=\min_i H(\mu_i)-\log m-\log q>0.             \tag{6}
$$
To check this, fix the entire past. The joint entropy of future actions and noises is at least $r\min_i H(\mu_i)$ by the chain rule, since each new noise has that entropy or greater given the past of the draws and the action. Revealing the action sequence costs at most $r\log m$. Given those actions the high precision residue determines all noises by injectivity. The lower $r$ digits cost at most $r\log q$. The conditional laws in the remaining chain rule are exactly $Q_{h,1}$, since the law of the future draws given the entire past depends only on $\lambda_0,Z_0\bmod q^r$. This proves (6), including its conditioning on past events.

## 4. Why stationary defects cannot persist

For $h\ge r$, condition on
$$
              \lambda_0,\quad Z_0\bmod q^h,\quad
              (i_j)_{j<r},\quad F\bmod q^h ,
$$
where the actions begin at index zero. The two windows of $Z_0$ and $F$ beginning at $h$ are conditionally independent, with laws $P_{0,h,k}$ and $Q_{h,k}$. Again the joint law of the actions and $F$ depends on the initial hidden value only through its lower $r$ digits. All observations through time $r-1$ are determined. Indeed, given the actions, the sum of the observation terms in (3) is prescribed modulo $q^r$, which determines the $C_j$ one by one by successive reduction modulo $q$. Each coefficient after removing $q^j$ is a unit. Thus $\lambda_r,Z_r\bmod q^{h-r}$ are also determined.

Writing $p=P_{0,h,k}$ and $s=Q_{h,k}$, the conditional output window in (3) has law a permutation of $p*s$, with convolution in $\mathbb Z/q^k$. The carry from lower digits is fixed. We have
$$
         0\le\mathbb E[H(p*s)-H(p)]
                        \le e_{h-r,k}-e_{h,k}.                    \tag{7}
$$
Here the right inequality follows by conditioning on the smaller data at time $r$. The left follows since convolution averages translates. For fixed $k$, the right side tends uniformly to zero for $h\ge r+\lfloor\sqrt r\rfloor$.

Suppose $H(p*s)=H(p)$ and the first base-$q$ digit of $s$ is not deterministic. By strict concavity all translates of $p$ by the support of $s$ agree, so $p$ is invariant under a difference not divisible by $q$. Since $q$ is a prime power, the subgroup it generates contains every multiple of $q$. Consequently under $p$ all digits after the first are conditionally uniform given the lower ones. This is the elementary subgroup mechanism in [Garcia-Labiad, Lemma 4.2](https://doi.org/10.5281/zenodo.24295035).

For fixed $k\ge2$ let $V(p)$ be the sum over digit positions $1,\ldots,k-1$ of the expectations under $p$ of $b$ of the corresponding conditional digit distributions. This is continuous even at zero parent probabilities because each such contribution is bounded by the parent probability. The product of $V(p)$ with the first-digit entropy of $s$ vanishes whenever the nonnegative continuous entropy gain in (7) is zero. Compactness and boundedness therefore show that its expectation tends uniformly to zero in the indicated range. Conditioning as above gives
$$
         \mathbb E\left[U_h\sum_{i=1}^{k-1}D_{0,h+i}\right]=o(1).
$$
By (5) the same holds replacing $D_{0,h+i}$ by $D^*_{h+i}$.

Take the past event $E=\{\exists t\in\mathbb Z:D_t^*>0\}$. It is invariant under shifts, up to null sets. By stationarity
$$
       \Pr(E,\ D_1^*=\cdots=D_{k-1}^*=0)\longrightarrow0
                                 \quad(k\to\infty).
$$
Indeed the event that the nonempty set of positive indices has a last element is null, since the events prescribing that last element are disjoint translates. For each $\epsilon>0$ we may therefore fix $k$ and then $\eta>0$ such that
$\Pr(E,\sum_{i=1}^{k-1}D_{h+i}^*<\eta)<\epsilon$ uniformly in $h$. Since $U_h\le\log q$, the product estimate gives
$$
       \mathbb E[1_E U_h]\le\epsilon\log q+o(1)/\eta
            \qquad(h\ge r+\lfloor\sqrt r\rfloor).
$$
Sum over the range in (6), bounding the first $O(\sqrt r)$ terms trivially. Let $r\to\infty$ and then $\epsilon\to0$. We get $\Pr(E)=0$. Thus $\lim d_h=\mathbb E D_0^*=0$ and in particular $d_0=0$, proving the carry lemma.

## 5. Two actions for inverse words

Write $\alpha=\log_2 3$. Fix $a>a_*$, so $\Delta(a)>0$ and $a>\alpha$ since $h(a)\le a\log2$ by comparison with the fair geometric law. The inequality is strict unless $a=2$. For large even $L=2N$ take $q=3^L$. We use two actions, both with a list
$$
                 0=d<u_1<\cdots<u_{L-1}<A
$$
of integers and noise
$$
       B=\frac{2^{-d}-1}{3}+\sum_{i=1}^{L-1}3^{i-1}2^{-u_i}
                                  +3^{L-1}2^{-A}.                  \tag{8}
$$
The boundary term at the end is included so the total $A$ can vary between actions. The initial $d$ is zero for both noise laws. We will later edit the second action, allowing other even $d$.

* In the regular action set $A=\lfloor aL\rfloor$ and choose the interior positions uniformly among the $N_L=\binom{A-1}{L-1}$ possibilities.
* In the reserve action set $A=27N$. Put $u_{2j}=27j$ for $1\le j<N$ and choose independently $u_{2j+1}$ uniformly from $27j+17,\ldots,27j+26$ for $0\le j<N$.

For every fixed action sequence, (2) is a finite sum $\sum_{i=1}^{rL}3^{i-1}2^{-T_i}$ with strictly increasing positive exponents. Its last exponent is the power of two in the reduced denominator, since the final numerator term is odd at that denominator. Subtract the last term and iterate to recover the entire list. This proves the required injectivity. The two noise entropies are $\log N_L=Lh(a)+o(L)$ and $N\log10$, each exceeding $\log q+\log2$ for large $L$. Both $2^A>q$ as well.

For a reserve block we can add any residue modulo $q$ to $B$ by an edit that leaves the hidden odd positions unchanged. Replace the even positions, including $d$ at position zero, by $27j+2t_j$ with $0\le t_j\le8$, $0\le j<N$. The positions stay ordered. The change due to this position is
$$
                   3^{2j}2^{-27j}(4^{-t_j}-1)/3.
$$
As $4$ has order nine modulo $27$, the quotient ranges over every class modulo nine. Hence successive choices determine any desired change, two trits at a time. The **entire** ternary change is known once the requested residue is given, by fixing one deterministic such procedure. It reveals no hidden positions.

## 6. Producing a uniform source

Initialize the hidden state at $Z_0=0$ with posterior $\lambda_0$ a point mass. Given the current posterior $\lambda$, let $p$ be the law of $(Z+B)\bmod q$ for the regular action. Select the reserve action with probability
$$
                   \tau(\lambda)=1-\frac{1}{q\max_x p(x)} .
$$
This is continuous and vanishes whenever $\lambda\bmod q$ is uniform. By the carry lemma and the observation on empirical measures in §1,
$$
              \sum_{j<r}\mathbb E\tau(\lambda_j)=o(r)
                                    \quad(r\to\infty)             \tag{9}
$$
for fixed $L$. Otherwise some subsequential weak limit would have positive integral of $\tau$.

Always run the hidden process and posterior updates with the original noise and record the unedited $C$. For the physical words proceed as follows. In a regular action keep the original word and take $C'=C$. In a reserve action choose $C'$ independently of the hidden variables given the past and this action, with distribution
$$
                  \frac{q^{-1}-(1-\tau)p(x)}{\tau}
                                \quad(x\bmod q).
$$
It is nonnegative by the choice of $\tau$, and the action never occurs when $\tau=0$. Make the edit of §5 with requested change $C'-C$ modulo $q$. Thus $C'$ is uniform conditional on the past before choosing the action. Here the public past records previous actions, observations $C$ and independent random numbers used for selecting actions and corrections. It never includes the random draws of the hidden noises. The edits are functions of this information and give no additional information about hidden values. The conditional law of the hidden value is therefore precisely the posterior used above.

Let $B'_j$ be the edited noise and set $Y=\sum_{j\ge0}q^j2^{-S_j}B'_j$. Its next base-$q$ digit at time $j$ is a known translate of $2^{-S_j}C'_j$ modulo $q$. Indeed, by (3) and $Z_0=0$, modulo $q^{j+1}$,
$$
              Y\equiv\sum_{i<j}q^i2^{-S_i}(C_i+B'_i-B_i)
                                       +q^j2^{-S_j}C'_j .
$$
The earlier terms are known in full, and $S_j$ is known before the action. Thus $Y$ has Haar law on $\mathbb Z_3$.

Set $T_0=0$ and use the edited exponents
$$
 T_{1+jL}=1+S_j+d'_j,\qquad
 T_{1+jL+i}=1+S_j+u'_{j,i}\quad(1\le i<L).
$$
These are strictly increasing. By (8) the ternary source is
$$
              \rho=\sum_{k\ge1}3^{k-1}2^{-T_k}=(1+3Y)/2 .
$$
Indeed the contribution at the next boundary with $d=0$ is already included at the end of each block, and the displacement is accounted for at the start of the next one. Hence $\rho$ is uniform on the unit class $2^{-1}\bmod3$. Every gap $T_i-T_{i-1}$ is legal at its turn since applying that inverse step strips off the first term, leaving a series of the same form with unit first term.

## 7. Direct conclusion for Haar roots

The identity $\Theta_\infty=1/a_*$ follows directly from §§1–6. In the notation of [Leen, §5](https://doi.org/10.5281/zenodo.23268829), for Haar-almost every unit root $x$ we prove
$$
            \sup_w\liminf_{t\to\infty} N_t(w)/t=1/a_* ,
$$
where $N_t$ counts odd inverse steps in the first $t$ shortcuts of an infinite legal path. A gap of size $e$ consists of $e-1$ doublings and one odd inverse shortcut.

In (9) the realised number of reserve actions is in fact $o(r)$ almost surely. Let $K$ denote the transition kernel on posteriors. For each continuous test function $f$, the bounded martingale differences $f(\lambda_{j+1})-Kf(\lambda_j)$ have averages tending to zero almost surely. Take a countable uniformly dense set of tests, which exists since the state space is compact metrizable. By telescoping and the Feller property every subsequential weak limit of the empirical measures is stationary almost surely. Hence the empirical mean of $\tau$ tends to zero by the carry lemma. Another bounded martingale difference average gives the same conclusion for the actual reserve indicators.

For fixed $a>a_*$ and large even $L$, the path supplied in §6 therefore has $T_n/n\to\lfloor aL\rfloor/L$ almost surely. The intermediate gaps are bounded for these fixed choices. The path has odd frequency at least $1/a$. Since its initial root is uniform on the class $2\bmod3$, almost every root in that class admits such a path, by disintegration. One initial doubling transfers the conclusion to the other class, since multiplication by two sends its Haar law to the first class and adds just one to the first gap. Take a countable sequence of $a$ decreasing to $a_*$.

Conversely, for $1<a<a_*$ there are $\binom{\lfloor an\rfloor}{n}$ positive gap words of length $n$ with sum at most $an$. The Haar probability of legality of each word is $3^{-n}$, as the affine inverse maps contract by a factor three at each step and carry every unit endpoint back to a legal root. By Stirling the union bound decays exponentially since $\Delta(a)<0$. Borel–Cantelli and a countable sequence increasing to $a_*$ give the matching upper bound simultaneously on all paths. In particular, on Haar-typical roots the minimum cost through $n$ odd steps divided by $n$ also tends to $a_*$. By bounded convergence, both unit-class means of $m_n/n$ converge to $a_*$. Their maximum has the same limit. Subadditivity of the unnormalized maxima of the means, as proved in [the early range argument, §1](CollatzEarlyRange.md), now gives $\kappa=a_*$.

The [finite check](../checks/verify_carries.py) encloses the root by the series for $2\operatorname{arctanh}((x-1)/(x+1))=\log x$ with a geometric tail. It also checks all edits through five editable positions and the exact law of a small two-block example. That example uses $L=2$, regular $A=4$ and reserve $A=27$. The entropy hypothesis is needed for sparsity in the limit. The uniform marginal holds even in this small example, where that hypothesis fails.

## 8. Passing to the minimum over roots

Write $S_M(v)=\sum_{1\le e\le M}\exp(ve)$ on the allowed domain. The law proportional to $\exp(ve)$ has mean strictly increasing in $v$ since the derivative of its mean is its positive variance. Its means fill the interior of the allowed range. By relative entropy with respect to this law,
$$
            h_M(a)=\inf_v\{\log S_M(v)-va\}
$$
for all allowed means, also at finite endpoints by limits. At infinite cap the maximizing law is geometric with success probability $1/a$ for $a>1$, giving the displayed formula for $h$. Comparison to $2^{-e}$ gives $h_M(a)\le a\log 2$.

For a fixed word of length $n$, the uniform probability of legality on $U$ is $3^{-n}$ as in §7. The integral of $Z_{M,n}$ is $3^{-n} S_M(v)^n$. Hence $P_M(v)\le\log S_M(v)-\log3$, and
$$
                     H_M(a)\le h_M(a)-\log3 .                     \tag{10}
$$
On $[a_M,b_M]$, $H_M(a)\ge0$. Indeed for $v<0$ retain a minimum-cost word at every source to get $P_M(v)\ge v a_M$. At finite cap and $v\ge0$ use maximum-cost words to get $P_M(v)\ge v b_M$.

For $a<a_M$, fix an allowed $w$ and take $v<w$. At the root with the greatest minimum cost $m$ at length $n$,
$$
              Z_{M,n}(x,v)\le \exp((v-w)m) S_M(w)^n .
$$
Thus $P_M(v)-va\le v(a_M-a)-w a_M+\log S_M(w)$, tending to $-\infty$ as $v\to-\infty$. The analogous estimate with $v>w$ at the least maximum cost gives $H_M(a)=-\infty$ for $a>b_M$ at finite cap.

For the reverse inequality at infinite cap use §§5–6 with any $a>a_*$. For $n=1+rL$ let $W$ denote the first $n$ actual gaps. They determine all the regular words once the actions are supplied. One convenient entropy bound uses the sequence of actions and original draws through block $r-1$. Its entropy by the chain rule is at least $(r-o(r))\log N_L$, since the expected number of reserve actions is $o(r)$ by (9). Given $W$, the actions cost at most $r\log2$ to specify, and the original reserve words cost at most $o(r)N\log10$ by their expected count. Therefore
$$
                H(W)\ge r(\log N_L-\log2)-o(r),
       \qquad \mathbb E T_n=r\lfloor aL\rfloor+o(r),
$$
at fixed $L$, as $0\le d'_r\le16$.

At fixed $L$, all these gaps are bounded by $M_L=\max(\lfloor aL\rfloor+16,26)$. By [the word transfer lemma, §3](CollatzCarryTransfer.md), for every $v<0$,
$$
 (n+1)P_\infty(v)\ \ge\ (n+1)P_{M_L}(v)
 \ \ge\ H(W)-n\log3-\log2+v\mathbb E T_n-6|v|.
$$
The transfer first closes the law of the random path with one extra move and then uses the uniform stationary limit of a positive finite rule. Dividing by $n+1$, letting $r\to\infty$ and then $L\to\infty$, we get
$$
                   P_\infty(v)\ge\Delta(a)+va.
$$
Pass to the limit $a\downarrow a_*$ as well. Together with (10) and the result off the feasible interval, this proves $a_\infty=a_*$ and $H_\infty(a)=\Delta(a)$ on that interval.

## 9. Finite caps

For each $M\ge26$, let $h_M(a)$ denote the maximum entropy of a distribution on $\{1,\ldots,M\}$ of mean $a$. Then $[a_M,b_M]$ is exactly the closed interval where $h_M(a)\ge\log3$, and
$$
                     H_M(a)=h_M(a)-\log3
                            \qquad(a_M\le a\le b_M).
$$
Indeed for $h_M(a)>\log3$ choose regular blocks as above but restrict $u_{L-1}=A-1$ and all the first $L-1$ gaps to $[1,M]$. The number of choices has logarithm $L h_M(a)+o(L)$. For the lower bound round the counts of labels $3,\ldots,M$ in the maximizing exponential distribution multiplied by $L-1$. Then solve for the counts at one and two to give exact length $L-1$ and total $A-1$. All counts differ from their expectations by $O_M(1)$ and are eventually positive. Use Stirling's formula. The reverse bound follows by exponential weighting at the maximizing parameter.

Every gap of the concatenation meets the cap. At the next boundary the final gap of a regular block increases from one by at most 16. The distances from an edited even position in a reserve block to the following odd position are between one and 26. From any such odd position to the next edited even position, including the next boundary, they are also between one and 26. The initial exponent is at most 17.

Repeat the transfer for every real $v$ at this fixed cap. Condition (1) holds for large $L$ since $a\log2\ge h_M(a)>\log3$. Thus $P_M(v)\ge h_M(a)-\log3+va$ throughout the open interval of means with $h_M(a)>\log3$, and then on its closure by continuity. This interval is nonempty since the maximum of $h_M$ is $\log M$. The claimed identification follows from (10) and the estimates at and outside the extreme costs.
