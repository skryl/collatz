# Three surviving classes and the leading frequencies of mixed patterns

We give a sharpening of the [short window estimate](CollatzShortWindows.md). It first concerns fair binary digits alone. Suppose a set $\mathcal I\subseteq\{0,\ldots,D-1\}$ has $m\ge2$ elements. Put
$$
       a=\log_2 D,\qquad \lambda=\sqrt{a\log(2m)}.
$$
After $t$ shortcut steps let $K_t$ count the distinct affine states on the common unread suffix, using a uniform binary anchor. Write $G_t$ for the range of the odd counts and $L=\lim_t\mathbb E G_t$. The short window estimate gives $1\le L\ll\lambda$. We prove
$$
 \Pr(K_t\ge3)\ll\frac{L\lambda}{t},
 \qquad
 \mathbb E[G_t\mathbf1_{\{K_t\ge3\}}]\ll\frac{L\lambda}{\sqrt t}
                    \qquad(t\ge C a).                                  \tag{1}
$$
For all $D$ consecutive starts, the first bound is $O((\log D)^2/t)$. Compare the [order $(\log D)/\sqrt t$](CollatzCriticalLaw.md) for at least two classes when $\log D=o(\sqrt t)$. For any fixed family the first bound in (1) is $O(1/t)$. As a consequence we can describe the first-order frequencies of **all** nonconstant binary patterns, uniformly over events involving those patterns, by finite-prefix splits into exactly two classes.

## 1. Three initial states

Start from three affine states $3^{q_i}Z+b_i$ with a common fair unread suffix $Z$, allowing arbitrary initial integer charges $q_i\ge0$. At each step expose one bit, apply the shortcut, and add one to each charge whose input was odd. At each time both the slope on the unread suffix and the constant term are known. Equality of these affine states persists. Let $B_t$ be the event that all three are still distinct and let $p_t=\Pr(B_t)$. For a pair ordered by charge write its initial states as $w,3^g w+c$, and write $z=c/3^g$ for the normalized offset. Use the integer parameter
$$
                 H=1+G_0+\left\lceil\log(2+\max|z|)\right\rceil ,
$$
taking the maximum over the three pairs. We show
$$
                            p_t\ll H^2/t.                            \tag{2}
$$

**Offset and tie costs.** The [fair pair proof](CollatzFairPairProof.md) applies to these states since each has odd slope. Its square-root contraction has a fixed factor $\chi<1$ and bounded additive term. After $C H$ steps each pair has bounded square-root moment and expected gap $O(H)$, using the deterministic bound on charge changes. Applying its tail bound (3) for the rest gives
$$
                        p_t\ll\min(1,H/\sqrt t).
$$
At a later time $s\ge C_0 H^2$ the sum $W_s$ of $1+\sqrt{|z(s)|}$ over the three pairs satisfies
$$
          \mathbb E\,[\mathbf1_{B_s} W_s]\ll
                     p_{\lfloor s/2\rfloor}+e^{-c_0 s}.             \tag{3}
$$
Indeed replace the event by $B_{\lfloor s/2\rfloor}$ and apply the contraction over the remaining time. The first term pays the additive cost and the exponentially small factor multiplies bounded moments. By [the tie-visit bound (2)](CollatzFairPairProof.md), (3) also bounds, up to a constant, the expected total number of times $u\ge s$ at which $B_u$ holds and any two charges tie.

**A product with no positive drift off the ties.** At each time order the three charges and denote the successive gaps by $u_t,v_t$. Write $P_t=u_t v_t$. Once two states agree, $P_t$ stays zero. While both gaps are positive, the current order persists through the next step, allowing equality. Each gap has mean increment zero. When both increments are nonzero they have opposite signs, because they are successive differences of three bits. Thus
$$
                \mathbb E(P_{t+1}\mid\mathcal F_t)\le P_t
                        \quad\text{if }u_t v_t>0.
$$
At a tie the next product is at most $G_t+1$ since at least one of the two new gaps is at most one. Here $\mathcal F_t$ records the exposed bits.

For every integer $s\ge C_0H^2$, the expected total positive drift over $[s,2s)$ is at most
$$
             C\sqrt s\log(2s)\,p_{\lfloor s/2\rfloor}+Cs^{-2}.       \tag{4}
$$
Indeed, outside an event of probability $O(s^{-5})$, all spans on this interval are at most $C\sqrt s\log(2s)$, by the binomial tail for the three paths and $G_0\le H$. On the exceptional event the sum of the bounds $G_t+1$ is $O(s^2)$ deterministically. On the rest use (3) for the number of ties. This bounds the expectation of the sum of the positive parts of the conditional drifts, including on shortened intervals.

**Improving the survival estimate.** At time $s$ select the closer pair of charges on $B_s$. Triple survival for another $s$ or $s+1$ steps requires survival of that pair. Its gap is at most $\sqrt{P_s}$. By the pair bound, Cauchy–Schwarz and (3), for $t=2s$ or $2s+1$,
$$
 p_t\ll s^{-1/2}\left(\sqrt{p_s\,\mathbb E P_s}
                    +p_{\lfloor s/2\rfloor}+e^{-c_0s}\right).        \tag{5}
$$

At $s_*=\lceil C_0H^2\rceil$, $\mathbb E P_{s_*}\ll H^2$ by the second moments of the centered charges. Sum (4) over dyadic times from $s_*$ using $p_s\ll H/\sqrt s$. This gives
$$
            \mathbb E P_s\ll H^2+H\log^2(2s).
$$
Use this in (5) to get $p_t\ll H^{3/2}t^{-3/4}\log(2t)$, extending the bound by a constant to earlier times. Substitute this estimate back in (4). Now the total subsequent drift is
$$
 \ll 1+H^{3/2}\sum_{j\ge0}
              (2^j s_*)^{-1/4}\log^2(2^{j+1}s_*)
 \ll 1+H\log^2(2H)\ll H^2.
$$
Thus $\mathbb E P_s\ll H^2$ for all $s\ge s_*$. Finally (5), still using the first pair bound at $\lfloor s/2\rfloor$, gives
$$
                  p_t\le C H\sqrt{p_s/s}+ C H/s .
$$
Induction with $p_s\le C_1H^2/s$ closes for sufficiently large absolute $C_1$, since $t\le3s$ and $C_1$ dominates $3C(\sqrt{C_1}+1)$. This proves (2).

## 2. Moments of the number of classes

Return to the original family and write $J_t=K_t-1$. For all fixed real $p\ge 2$ and $t\ge C_0 a$,
$$
            \mathbb E G_t^p\ll_p L\big(\lambda^{p-1}
                                          +t^{(p-1)/2}\big).         \tag{6}
$$
This is the [short window argument, §2](CollatzShortWindows.md) with third moments replaced by $p$th moments. At $b=\lceil C_0 a\rceil$ the geometric estimate at spacings $O(\lambda)$ bounds the first term. From $s$ to $s+u$ with $u\le s$ the change has $p$th moment $O_p(u^{p/2}\mathbb E J_s)$. Sum norms on the dyadic intervals using $\mathbb E J_s\ll L/\sqrt s$.

We claim for fixed $p=1,3/2,2,\ldots$ that
$$
               \mathbb E J_t^p\ll_p L/\sqrt t
                          \qquad(t\ge C_p\lambda^2).               \tag{7}
$$
The first moment was proved in the short window estimate. For the induction set $s=\lfloor t/20\rfloor$. We use the conditional version of the sorting estimate from that proof. Retain one member per class at $s$ when $J_s>0$, sort at $10s$, and sum the surviving edges at $t$. The square-root contraction costs $O(J_s)$ conditionally, and the expected span at $10s$ is at most $G_s+C\sqrt{s\log(2J_s)}$ by the centered binomial tail for the retained members. Thus
$$
 \mathbb E(J_t\mid\mathcal F_s)
       \ll (G_s+J_s)/\sqrt t+\sqrt{\log(2J_s)}
                    \qquad (J_s>0,\ s\ge C_0 a).
$$
Use $J_t\le J_s$ to multiply this by $J_s^{p-1}$ for a bound on the conditional $p$th moment. For the product with $G_s/\sqrt t$ apply Young's inequality with conjugate exponents $(2p-1)/(2p-2)$ and $2p-1$. The powers are then $J_s^{p-1/2}$ and $(G_s/\sqrt t)^{2p-1}$. The logarithm term is bounded using $\sqrt{\log(2J_s)}\ll\sqrt{J_s}$. By induction and (6), when $t\ge C'_p\lambda^2$ we obtain
$$
           \mathbb E J_t^p
            \ll_p L/\sqrt t + t^{-1/2}\mathbb E J_s^p .             \tag{8}
$$

A crude starting bound is $\mathbb E J_v^p\ll_p a^{2p}$ for $v\ge C''_p a$. Indeed apply the [first slope crossing count, §4](CollatzFairPairProof.md) at $b=\lceil C''_p a\rceil$. All paths cross by $b$ except with probability at most $D\exp(-0.02b)$, and on success there are $O(b^2)$ classes. Use the trivial $D^p$ on failure, taking $C''_p$ sufficiently large. Iterate (8) a fixed integer $r\ge4p+1$ times, taking $C_p$ large enough that every step applies and the last time permits the crude bound. The last term is $O_p(t^{-r/2}a^{2p})=O_p(t^{-1/2})$ since $t\ge a$. This proves (7).

## 3. Summation over triples

Fix $v=\lceil C_2\lambda^2\rceil$ with $C_2$ large enough for (7) through moment six at $v$ and for the first moment at $\lfloor v/10\rfloor$. At the latter time keep one representative per class on $J_{\lfloor v/10\rfloor}>0$. At $v$ retain one per remaining class among these. On $J_v>0$ put $W=1+\sum_i\sqrt{V_i(v)}$ for them, and set $W=0$ otherwise. Here $V_i$ is the slope times $D$ plus the affine intercept, as in [the sorting estimate](CollatzShortWindows.md). Then
$$
                  \mathbb E W\ll L/\lambda .
$$
All normalized offsets at $v$ are bounded by $W^2$ on $J_v>0$. For each triple of representatives apply (2) conditionally starting there, with $H\ll1+G_v+\log(1+W)$.

For $t\ge2v$, every triple still distinct at $t$ is the image of some surviving triple from $v$. By (6), (7) and Cauchy–Schwarz,
$$
 \begin{aligned}
 t\,\mathbb E\binom{K_t}3
   &\ll\mathbb E[J_v^3(1+G_v^2+\log^2(1+W))]\\
   &\ll L/\lambda+
     (\mathbb E J_v^6)^{1/2}
          \big(\mathbb E G_v^4+C\mathbb E W\big)^{1/2}
     \ll L\lambda .
 \end{aligned}
$$
Here $\log^4(1+w)\ll w$ on $w\ge0$. This proves the first estimate in (1) for these $t$. For $C_0a\le t<2v$ use $\Pr(K_t\ge3)\ll L/\sqrt t$.

Write $E_t=\{K_t\ge3\}$. For $2v\le s\le t$ and $u\le\min(s,t-s)$,
$$
 \mathbb E\,[\mathbf1_{E_t}|G_{s+u}-G_s|^3]
   \ll u^{3/2}\mathbb E[\mathbf1_{E_s}J_s]\ll L\lambda\sqrt s .
$$
Use containment in $E_s$, center the binomial increments from one representative per class, and note $\mathbf1_{E_s}J_s\le2\binom{K_s}3$. Sum the $L^3$ norms over doublings from $2v$ to $t$, with initial moment $O(L\lambda^2)$ by (6). Thus $\mathbb E[\mathbf1_{E_t}G_t^3]\ll L\lambda\sqrt t$. Hölder with the first part of (1) gives the second part. Before $2v$ simply use $\mathbb E G_t\le L$.

## 4. A measure on two-class splits

A split $P$ is an unordered partition of $\mathcal I$ into two nonempty sets. Let
$$
 \mu_t(P)=\mathbb E[ G_t\mathbf1_{\{\text{the classes at }t
                                        \text{ give exactly }P\}}].
$$
Each weight is a finite, nonnegative dyadic rational. Once a split is present, the two classes can only persist or merge. Their absolute gap is a submartingale and is zero on merger. Thus each $\mu_t(P)$ increases weakly to a limit $\mu(P)$. Since the only missing positive span at $t$ is on $K_t\ge3$, by (1) and [the span estimate, (3)](CollatzShortWindows.md),
$$
         \sum_P\mu(P)=L,\qquad
         \sum_P|\mu(P)-\mu_t(P)|\ll L\lambda/\sqrt t
                         \qquad(t\ge C_0 a).                        \tag{9}
$$
Furthermore, $\mu(P)>0$ **if and only if** some finite prefix produces that split. A prefix with a positive gap already makes a positive contribution. If the two counts tie, the affine states differ by a nonzero integer $c$. While that offset is even it halves or is multiplied by $3/2$, dropping its two-adic valuation by one. At an odd offset the next parities differ. Hence the two classes persist until a positive gap is attained.

For any nonempty $\mathcal J\subseteq\mathcal I$,
$$
             L(\mathcal J)=\sum_{P\text{ separating }\mathcal J}\mu(P),
$$
where separation means meeting both parts. This follows by reading the span of $\mathcal J$ on each split at $t$ and bounding the remaining contribution by (1). In particular the distance $L(\{i,j\})$ between two offsets is a sum of elementary cut distances. Translation preserves the whole construction by uniformity of the binary anchor.

Return to integer anchors $1\le n\le X$, with $x=\log_2X$, and assume $\lambda=o(\sqrt x)$. Let $f$ be any invariant binary label of mean $h$ and put $c_h=2\sqrt{(1-\tfrac12\log_2 3)/\pi}\,h(1-h)$. A nonconstant binary pattern $w$ on $\mathcal I$ determines a split $P(w)$ by its two values. Then
$$
 \sum_{w\ \mathrm{nonconstant}}\left|
  \Pr\{(f(n+i))_{i\in\mathcal I}=w\}-
                 \frac{c_h\,\mu(P(w))}{\sqrt x}\right|
                   =o(L/\sqrt x).                                   \tag{10}
$$
To prove this, use the prefix $N=\lfloor\delta x\rfloor$ on each octave as in [the edge comparison, §3](CollatzShortWindows.md). We write $x$ here for the lower logarithm of that octave. Only $K_N=2$ needs to be analyzed. A single class cannot give a nonconstant pattern, and three or more cost $O(L\lambda/N)=o_\delta(L/\sqrt x)$. With two classes, each of the two orientations has conditional probability $c_hG_N/\sqrt x$ up to the edge error (7) in that proof. When summed over patterns and averaged the error is at most $(O(\delta)+o_\delta(1))L/\sqrt x$, since each prefix contributes to just two patterns. This gives (10) with $\mu_N$ in the main term. Apply (9), sum octaves and send $\delta$ to zero to finish.

For a fixed mixed pattern and $0<h<1$, a finite split witness is therefore equivalent to frequency of positive order $1/\sqrt x$. If no such prefix exists, the probability is $O_{\mathcal I}(1/x)$, by testing $K_{\lfloor x/2\rfloor}\ge3$ directly with an incomplete-period error $O(2^{-x/2})$. When $h$ is unknown, split witnesses alone cannot certify actual mixed labels.
