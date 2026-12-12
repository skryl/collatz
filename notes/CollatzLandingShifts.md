# How far can a landing histogram be shifted?

[Landing variation](CollatzLandingVariation.md) · [Landing sizes](CollatzLandingSizes.md) · [Fair pairs](CollatzFairPairProof.md)

Let $M$ be a uniform integer in $[X,2X)$, with $X,H,R$ positive integers. Write $\pi_M^H$ for the probability distribution on complete first landing records from uniform starts in $[M,M+H)$. The record is the first site at most $R$ under the shortcut map, the number of steps and the count of odd inputs up to arrival. Time zero is allowed. Record a single symbol in case of no visit. Put
$$
 V_H(M,D)=\|\pi_M^H-\pi_{M+D}^H\|_{\rm TV},
 \qquad m=\log_2 H,\quad a=\log_2(X/(RH)),\quad b=2^{-a}.
$$
Use LV for [Landing variation](CollatzLandingVariation.md), LS for [Landing sizes](CollatzLandingSizes.md), FP for [Fair pairs](CollatzFairPairProof.md). Logs without subscripts are natural, including entropy units.

## 1. Prescribed shifts

For $H\le B\le X/4$ define
$$
           \mathcal V(B)=\max_{|D|\le B}\mathbb E_M V_H(M,D).
$$
The integer shift can depend on all parameters except $M$. For $a$ sufficiently large,
$$
         \mathcal V(B)\ll
                \sqrt{\frac{1+\log(B/H)}{a}}.                       \tag{1}
$$
This also applies with the distance replaced by the supremum over the elapsed-cost tests in LV §3. The test can depend on the anchor after the shift has been chosen. LV (3) allows even the shift to depend on the anchor, with a larger upper bound when $B/H$ grows.

When $H,R\to\infty$ and $H=o(X)$, the exact criterion is
$$
          \mathcal V(B)\to0
        \quad\Longleftrightarrow\quad
                    a\to\infty,\qquad \log(B/H)=o(a).                \tag{2}
$$
If $a\to\infty$ and $\liminf \log_2(B/H)/a\ge1$, then $\mathcal V(B)\to1$. Section 4 below gives an information formula between these scales. Section 5 gives two-sided bounds for adjacent windows when $b$ is bounded away from zero or growing.

## 2. Comparing two blocks at each record

We use the construction of LV §§3.1–3.3 with a fixed $D$ and $|D|\le B$. It suffices to explain a change in the comparison at the charged record. Retain all notation of that proof. At record $i$, given the fair past $\mathscr F_i$, the common slope is $\lambda=2^{y_i}/H\le1$. For every such record set
$$
          W=\lfloor\lambda M\rfloor,\quad c=\lfloor\lambda D\rfloor,
               \quad r=\lceil C_w 2^{y_i}(1+Z_i)\rceil .
$$
Keep $Z_i\le2^{a/4}$ as in that proof. Since both slopes are equal and the intercept bounds are unchanged at a charged record, the states lie respectively in blocks of radius $r$ centered at $W$ and $W+c$, enlarging $C_w$ to cover both floor errors. All points stay above $R$ for $\ell=\lfloor a/3\rfloor$ further steps. Indeed both centers have size comparable to $(X/H)2^{y_i}$ since $B\le X/4$, and $r=o((X/H)2^{y_i})$ as $a\to\infty$.

Conditionally on $\mathscr F_i$ the offset $c$ is fixed, and $W$ has atoms $\ll(\lambda X)^{-1}$ over $O(\lambda X)$ consecutive integers, with $\lambda X\ge2^a$. Thus $W$ modulo $2^\ell$ is dominated by a constant times uniform. On this many bits compare endpoints and additional counts at date $\ell$. Use FP §4 for agreement within each block and FP (4) for agreement between the two centers. The conditional failure probability of these comparisons is
$$
 \ll_w
    \frac{1+y_i+\log(1+Z_i)
                    +\sqrt{1+y_i+\log(1+B/H)}}{\sqrt a}.            \tag{3}
$$
The block terms use the radii alone, and only the pair term uses $D$.

The failure event here is a function of $M,\mathscr F_i$. Given these data, the chance of charging $i$ is $\ll_w(1+y_i)^{-5}$ by LV (7b), without any conditioning on success before $i$. Multiply (3) by this last bound and sum over records using LV (7c) and Cauchy–Schwarz. The excluded event $Z_\zeta>2^{a/4}$ costs $O(2^{-a/2})$ as there. This gives (1), since the successful coupling has matched both costs and the state before a visit. All admissible tests agree on that event.

## 3. Detecting a change of scale

First, if $a$ is bounded above on a subsequence, then $\mathcal V(B)$ cannot tend to zero. In fact for any $c_0>0$,
$$
   b\ge c_0,\quad H=o(X)
            \quad\Longrightarrow\quad
      \liminf\mathbb E_M V_H(M,H)>0 .                                \tag{4}
$$
Use LV §5's separated windows with distance $L=KH$ for a sufficiently large **fixed integer** $K$ depending on $c_0$. The same decoded test gives mean distance at least $3/4$ eventually. The triangle inequality uses just $K$ adjacent comparisons, whose anchor laws differ from the original one by $O(KH/X)=o(1)$ in total variation.

It remains to consider $a\to\infty$ on a subsequence with $\log_2(B/H)/a$ bounded away from zero. Pass to a further subsequence so $m/a\to\gamma\in[0,\infty]$. Choose any $0<c<1$ smaller than the liminf of $\log_2(B/H)/a$. Set
$$
 K=2^{\lfloor ca\rfloor},\qquad H'=KH,\qquad a'=a-\log_2 K .
$$
By convexity of total variation,
$$
        \mathcal V(B)\ge
        \mathbb E_M\|\pi_M^H-\pi_M^{H'}\|_{\rm TV},                  \tag{5}
$$
since the second distribution averages the $K$ adjacent subwindow laws. Here $a'\to\infty$ and $H'=o(X)$.

For a probability vector $p$ and $t>0$ use the statistic
$$
     \mathcal F_t(p)=\sum_z p(z)\psi(tp(z)),
                   \qquad \psi(u)=\frac{u}{1+u}.
$$
Its absolute change between two laws is at most their total variation, since $(u\psi(tu))'=1-(1+tu)^{-2}\in[0,1]$. Its expectation is a bounded continuous test of a sampled mass multiplied by $t$.

If $\gamma<\infty$, take $t>0$ fixed. The lower bound in (5) has liminf at least
$$
   \mathbb E[\psi(tW_\gamma)-\psi(tW_{\gamma'})],
            \qquad \gamma'=\frac{\gamma+c}{1-c},                    \tag{6}
$$
where $W_r$ is LS (2) with parameter $r$ and $W_0=1$. Indeed the two windows have the corresponding limits for sampled masses. Using the same normals and coalescing distances in LS (2), $W_\gamma>W_{\gamma'}$ almost surely, proving strict positivity.

If $\gamma=\infty$, use $\mathcal F_{t\sqrt{m/a}}$ for any fixed $t>0$. By LS (3) the same argument gives the positive lower bound
$$
         \mathbb E[\psi(tZ)-\psi(t\sqrt{1-c}\,Z)],
              \qquad Z=\phi(G)(L_-+L_+)                              \tag{7}
$$
in the notation of LS. This proves necessity in (2). Finally, when all $0<c<1$ are available, first take $c\uparrow1$ in (6) or (7), then $t\to\infty$, obtaining one. The subsequence argument proves the stated limit.

## 4. How much does the record say about the subwindow index?

Use the definitions of §3 with $H,R,a\to\infty$, but allow any integer $K\ge1$ with $\log_2 K/a\to c\in[0,1)$, taking $H'=KH$. For each anchor sample a start uniformly from the longer window. Let $I_M$ be the mutual information between its record and the index in $\{0,\ldots,K-1\}$ of its subwindow. Then
$$
 I_M=\mathcal H(\pi_M^{H'})
          -K^{-1}\sum_{j=0}^{K-1}\mathcal H(\pi_{M+jH}^H)             \tag{8}
$$
with entropy in nats. With $m/a\to\gamma$ as before,
$$
 \begin{aligned}
    \mathbb E_M I_M &\longrightarrow
     E\left(\frac{\gamma+c}{1-c}\right)-E(\gamma)
                                             &&(\gamma<\infty),\\
    I_M &\longrightarrow \tfrac12\log\frac1{1-c}
                  \quad\text{in every finite }L^p(M)
                                             &&(\gamma=\infty),
 \end{aligned}                                                      \tag{9}
$$
where $E(r)=\mathbb E[-\log W_r]$. In particular the two expressions are positive exactly for $c>0$.

For finite $\gamma$ this follows from the bounded moment and entropy limits of LS §7. Replacing the uniform anchor by a translate of distance at most $H'=o(X)$ costs $o(1)$ in mean uniformly, by Cauchy–Schwarz on the boundary strips using the bounded second moments at scales $X$ and $2X$. The mean entropy in the limiting ranked law equals $E(r)$ by sampling one atom with probability given by its mass. For infinite $\gamma$, use LS (15) on both sizes. Its error on translated anchors still tends to zero in $L^p$ uniformly. Indeed cover by the same two octaves, changing $a$ by one on the second octave, which changes the expansion by $o(1)$. Apply Jensen to the average of these errors. The subwindow probabilities of a failed landing average to exactly that of the whole window. Thus the difference in (8) equals
$$
   (1-\pi_M^{H'}(\infty))\,
          \frac12\log\frac{(m+\log_2 K)a}{m(a-\log_2 K)}
                                +o_{L^p}(1).
$$
The prefactor tends to one in every finite $L^p$ by LV (9), proving (9) here. This cancellation matters when $R$ grows slowly.

## 5. Adjacent windows at and above the transition

Assume $H,R\to\infty$, $H=o(X)$ and $R=o(X)$. Use $\beta=.08103$ in the [finite deadline bound](CollatzDeadline.md), FD, with its [improved barrier](CollatzExcursions.md). We have
$$
 \begin{aligned}
 \mathbb E_M\min_{|D|\le H}(1-V_H(M,D))
                         &\gg \min(1,1/b),\\
 \mathbb E_M\max_{|D|\le C H}
    \big(\min(1,|D|/H)-V_H(M,D)\big)
                         &\ll_C 1/b+R^{-\beta}
                           \qquad(C>0).
 \end{aligned}                                                       \tag{10}
$$
In particular when $b$ stays between two fixed positive constants, the expected distance for adjacent windows is bounded away from zero and one, by (4) and (10). For $1\le b\le R^\beta$, their mean overlap $1-\mathbb E V_H(M,H)$ has order $1/b$. The upper bound in (10) uses FD's ineffective constants.

### 5.1. Near the common boundary

Choose a small absolute $\eta>0$ and put
$$
                   h=\lfloor\eta\min(H,X/R)\rfloor .
$$
This tends to infinity. If $|D|\le H-h$ the two windows share at least $h$ starts and their record overlap is at least $h/H$. For $H-h<D\le H$ compare the last $h$ sites of the first window with the first $h$ sites of the other. The starts of these short windows differ by at most $h$. Their overlap, multiplied by $h/H$, is a lower bound on that of the original windows. For $-H\le D<-H+h$ use the first $h$ sites of the first window and the last $h$ of the other. The two reference anchors for the short windows are $M+H-h$ and $M$.

The expected maximum distance among these short comparisons is at most
$$
                 O\left(1/\sqrt{\log(1/\eta)}\right)+o(1)
$$
by LV (3) at width $h$ and displacement bound $h$. The first reference anchor differs from uniform by at most $H/X$ in total variation. Choose $\eta$ making the displayed upper bound less than $1/2$ eventually. This proves the first part of (10).

### 5.2. A decoding estimate with power error

For a finite record $(u,k,q)$ let $\widehat n=2^k3^{-q}u$. Under the uniform law on $[X/2,4X)$ there is a good set of starts with finite landing such that
$$
    \Pr(\text{bad})\ll R^{-\beta},\qquad
    \mathbb E[(\widehat n-n)\mathbf 1_{\rm good}]\ll X/R .           \tag{11}
$$

Write $d=1-(\log_2 3)/2$. To show this take $\beta<\beta'<.081031$, so FD applies with $\beta'$. For $U=2^jR$ with $j\ge1$ up to the first $U\ge4X$, set
$$
                 A_{U,t}=\{z\le U:H_{U/2}(z)>t\},
                     \qquad \delta_{U,t}=|A_{U,t}|/U
$$
on positive integers, using $H_B$ for first passage to $[1,B]$. There are constants $c,C_0>0$ such that
$$
 \begin{aligned}
 \delta_{U,t}&\ll e^{-ct}  && (0\le t\le C_0\log U),\\
 \delta_{U,C_0\log U}&\ll U^{-\beta'} .
 \end{aligned}                                                       \tag{12}
$$
For the second claim use FD (1) with empty forbidden set at threshold $U/2$ and source length $U$, taking $C_0$ sufficiently large. For the first, up to $\lfloor\log_2 U\rfloor$ steps the parity word law is dominated by twice uniform by complete periods. Except with probability exponentially small in the number of steps, the slope is at most $2^{-d\lfloor t\rfloor/2}$ by Hoeffding, and the intercept is at most $(3/2)^{\lfloor t\rfloor}=o(U)$ uniformly. This gives a landing by that time, allowing a constant for small $t$. Use monotonicity up to $C_0\log U$ with a smaller positive $c$.

Sending the time parameter to infinity in FD (1) at threshold $U$ bounds the probability of failing to land or landing in $A_{U,t}$ by
$$
    \ll U^{-\beta'}+
       \delta_{U,t}\big(1+\min(\log U,\log(1/\delta_{U,t}))\big)^{2-\beta'}.
$$
The source $[X/2,4X)$ is dominated by a constant times the uniform law up to $8X$, as needed also for the largest $U$. This expression is $O(U^{-\beta})$ at $t=C_0\log U$.
For $0\le t\le C_0\log U$ it is $O(U^{-\beta'}+e^{-c't})$ by (12), since the second term is $O(\sqrt{\delta_{U,t}})$.

Keep the event that all successive passage differences $D_j=H_{U/2}-H_U$ are finite and at most $C_0\log U$. The lost probability is $O(R^{-\beta})$ by the geometric sum, and $\mathbb E[D_j\mathbf1_{\rm good}]\ll1$ uniformly by summing the last tail. Up to first landing at $R$, the exact multiplicative correction gives
$$
   0\le\log(\widehat n/n)=
         \sum_{\substack{0\le i<k\\T^in\ {\rm odd}}}
                       \log\left(1+\frac1{3T^in}\right)
            \le\sum_{j\ge1}\frac{2D_j}{3\cdot 2^j R}.
$$
Indeed all states between successive landings, excluding the last one, exceed $U/2$. On the retained event this upper bound is $O((1+\log R)/R)$ and its restricted mean is $O(1/R)$. Exponentiating proves (11).

### 5.3. One-sided counting at a boundary

The excess overlap after deleting the identical part of two starting intervals equals the overlap of the two residual record subprobabilities. In symbols this is exactly the expression inside the maximum in (10), since subtracting the same subprobability from both measures preserves their signed difference. A finite matched residual record with left start $n$ and right start $n'$ must satisfy $\widehat n=\widehat n'\ge n'$. There are two boundary conditions, one for each sign of the shift.

* For $D\ge0$, $M\le n<M+H\le\widehat n$.
* For $D<0$, $M-CH\le n<M\le\widehat n$.

Thus even after taking the maximum, count each possible left start with weight $1/H$ against these two boundary tests, including all bad starts in their respective left ranges. This bounds the maximum since matched mass at any label cannot exceed its left mass.

For each good start $n$ the number of integer boundaries strictly above $n$ and at most $\widehat n$ is at most $\widehat n-n$. For a bad start merely bound the number of possible anchors by $O_C(H)$. All starts lie in $[X/2,4X)$ eventually. Summing first over anchors, then over starts and using (11), gives the upper bound in (10). This counts the finite matching possibilities without a separate estimate for each shift.
