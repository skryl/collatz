# The earliest actual Collatz arrival in almost every window

Let $C$ be the ordinary Collatz map, $C(n)=3n+1$ at odd inputs and $C(n)=n/2$ at even inputs. Write $\tau(n)$ for the first visit to 1, with value infinity if there is no visit. For large real $X$ and a prescribed integer width $W$ define
$$
 L=\log_2 X,\qquad w=\log_2 W,\qquad M=L-w,\qquad
 \alpha=\log_2 3,\quad a=1+\alpha,\quad
 \mu=\frac{3}{2-\alpha}=7.2282625189\ldots .
$$
The predicted earliest ordinary time for a window of width $W$ is
$$
             P=w+\mu M=\mu L-(\mu-1)w .
$$
All statements about almost every window refer to all but $o(X)$ integer anchors $n\in[X,2X)$ as $X\to\infty$. The width may depend on $X$ and is fixed before the anchor is sampled.

## Results and inputs

Use [the rotation estimate, Theorem 2](CollatzRotation.md). For $Y=2^x$ and $F$ any function from the nonnegative integers and infinity to $[0,1]$, set
$$
 g_{x,F}(s)=F(\tau(\lfloor Y2^{\{s\}}\rfloor)),\qquad
 R_Jg(s)=\frac1J\sum_{j=0}^{J-1}g(s+j\alpha).
$$
On the circle with its probability measure we have
$$
       \sup_F\left\|R_Jg_{x,F}-\int g_{x,F}\right\|_2=o(1)
                                                        \tag{1}
$$
as $x\to\infty$ whenever $J/\sqrt x\to\infty$. Below we apply this at $x=M+C_*$ for a fixed positive constant $C_*$.

Suppose $M\to\infty$, $\sqrt M=o(J)$ and $20J\le w$. Under (1), for almost every window,
$$
 P-O(\sqrt{M\log M})\ \le\
          \min_{0\le i<W}\tau(n+i)\ \le\ P+O(J).                 \tag{2}
$$
In particular when $J=o(w)$ the saving over $\mu L$ is $(\mu-1)w+o(w)$. This is an estimate for actual first visits to 1. It strengthens an earlier lower bound and a matching upper bound for descent to a growing target in [the sliding-window note](CollatzWindowFront.md).

Here is a more detailed result with the modular routing input. For **any prescribed real time** $H\in[P,\mu L]$, almost every such window contains at least $c_1 J/\sqrt M$ distinct integer times within $C_1J$ of $H$ with this property. For each such time the window contains at least $\exp(c_2 J)$ disjoint runs, each of $\lfloor\exp(bJ)\rfloor$ consecutive integers, all making their first visit to 1 at exactly that time. The constants $b,c_1,c_2,C_1$ are positive and absolute. The runs belonging to distinct times are automatically disjoint. The exceptional set may depend on $H$, whose choice may vary with $X$.

For example, take $W=\lfloor\exp((\log X)^\beta)\rfloor$ with $1/2<\beta<1$, or $W=\lfloor X^\lambda\rfloor$ with $0<\lambda<1$. In either case one may take $J=\lceil 2M^\nu\rceil$ for a fixed $\nu$ strictly between $1/2$ and $\beta$ or $1$, respectively. Alternatively, choosing $J=\lfloor\varepsilon w\rfloor$ for a sufficiently small fixed $\varepsilon>0$ gives a positive power of $W$ both for the number and length of runs, with accuracy $O(\varepsilon w)$ in the prescribed time.

In addition to (1), the upper bound uses the whole-octave ordinary clock law and a fixed-shift pair estimate. It suffices that a fixed positive fraction of starts in $[Y,2Y)$ have $|\tau-\mu\log_2 Y|\le C_0\sqrt{\log_2 Y}$ for a fixed $C_0$. This follows from the fixed-target Gaussian law with positive basin density. The lower bound uses Weaver's translated first-passage estimate. The run strengthening additionally uses a logarithmic-time balanced merger and the bounded-offset modular inverse estimate. These are deductions using the indicated research results. [Ordinary clock law and references](CollatzLocalClock.md) · [Fair pair estimates](CollatzFairPairProof.md) · [Weaver, paper 191 v2](https://rstation.ai/problems/collatz/papers/191/v2)

## 1. Finding many usable seeds

Take $Y=2^{M+C_*}$ and $x=M+C_*$. The clock test
$$
 F(t)=\mathbf1_{\{|t-\mu x|\le C_0\sqrt x,\ t<\infty\}}
$$
has $\int g_{x,F}\gg1$ by the octave estimate, since the angular weight on each whole integer cell is comparable to $1/Y$. By (1) and Chebyshev, outside a phase set of measure $o(1)$ there are $\gg J$ good indices among any prescribed $J$ consecutive indices. Indeed changing the first index translates the phase.

For any fixed finite set of positive integer shifts $b'$, require also that $\tau(k+b')=\tau(k)$ for all these shifts, with $k=\lfloor Y2^{\{s+j\alpha\}}\rfloor$. For a uniform phase the chance of a failed equality is $O(x^{-1/2})$. Apply the fixed-shift balanced pair bound for $\lfloor x/2\rfloor$ shortcut steps and count the binary residues in the octave. Both paths remain above 1 throughout this prefix, so a balanced merger preserves first arrival. Each rotation preserves phase measure, hence by Markov's inequality the new requirement still leaves $\gg J$ good indices off an exceptional set of measure $o(1)$.

In particular, for any fixed $F_*>0$ and
$$
                  y=Y2^{\{s+j\alpha\}},
$$
at each good index we may choose an odd integer $u\equiv1\bmod6$ with
$$
        F_*+1<u-y<F_*+12,\qquad \tau(u)=\mu x+O(\sqrt M).          \tag{3}
$$
Use the six shifts starting at $\lceil F_*\rceil+3$. The constant $C_*$ is chosen sufficiently large that $2^{C_*}>32(F_*+12)$.

## 2. One early arrival without modular routing

For a real anchor $z\in[X,2X)$ put $s=\log_2(z/Y)$, and use good indices $J\le j<2J$ from Section 1 with $F_*=1$. The change of variables from phase to anchor costs at most an absolute multiple of $X$ in measure. For each good index,
$$
        A=\lfloor\log_2(z/Y)+j\alpha\rfloor,\qquad
                     y=z3^j2^{-A}.
$$
Starting at $u$ use $j$ inverse moves $I_e(v)=(2^ev-1)/3$ with $3\le e\le8$, each time choosing $2^ev\equiv4,7\bmod9$. Such an exponent exists because 2 generates the units modulo 9. Each output is an odd unit modulo 3 and returns to its input in $e+1$ ordinary steps. If $S_i$ are the cumulative exponents and $S=S_j$, the resulting integer is
$$
         2^S3^{-j}(u-\eta),\qquad
         \eta=\sum_{i=1}^j3^{i-1}2^{-S_i}\le1/5.
$$
Since $S\le8j$, $A-S\ge w-C_*-1-16J>0$ eventually. Multiply by $2^{A-S}$ to obtain a start $m$ with
$$
   0<m-z=z(u-\eta-y)/y<W/4,\qquad
   \tau(m)=A+j+\tau(u)=P+aj+O(\sqrt M).
$$
The clock equality holds because any predecessor path leading to $u>4$ cannot previously have reached the cycle through 1. This gives the upper half of (2). To pass to integer anchors $n$, use any good real $z\in[n,n+1)$, which leaves the resulting start inside $[n,n+W)$. A failing integer anchor costs a full unit interval of exceptional real anchors, apart from $O(1)$ boundary anchors.

## 3. Many runs at prescribed clocks

Let $\delta_*,F_*>0$ denote the constants in [the fixed-total routing argument, Section 3](CollatzPolynomialRuns.md). It gives $\gg(4/3)^j/(3^g\sqrt j)$ distinct odd endpoints of $j$ inverse moves with exponent sum $2j$, landing in a prescribed unit class modulo $3^g$ if $1\le g\le\delta_*(j-1)$. From a positive odd unit $u$ these endpoints have the form $(4/3)^j(u-\eta)$, $0<\eta\le F_*$. [Paper 48 v2, Section 9, Lemma 7 and proof of Theorem 8](https://rstation.ai/problems/collatz/papers/48/v2)

Take $D=\lfloor\exp(bJ)\rfloor$ for a sufficiently small constant $b>0$. By the [directed merger](CollatzDirectedMerger.md) there is a binary residue $0\le r<2^t$ at $t=\lceil62\log D\rceil$ such that
$$
 T^t(r+2^t k+i)=v+3^g k\qquad(k\ge0,\ 0\le i<D)
$$
with a common odd count $1\le g\le t$, $3\nmid v$, and $2^t v=3^g(r+E)$ for $0\le E<2^t$. Here $T$ immediately halves after each odd operation. These affine identities and $D\le2^t$ are detailed in [the polynomial run argument, Section 1](CollatzPolynomialRuns.md). Choose $b$ so small that
$$
      t\le J\min\left(1,\frac{\delta_*}{2},
                           \frac{\log(4/3)}{4\log3}\right)
$$
eventually.

For $z\in[X,2X)$ put $z'=3^g(z+E)/2^t$ and $s=\log_2(z'/Y)$. This phase ranges over an interval of length at most one, with inverse derivative $O(X)$ since $E\le2^J=o(X)$. Thus exceptional phase sets again cost $o(X)$ real anchors. Fix the index range before sampling the anchor. Write
$$
 G=\left\lfloor\frac{w-4J}{2-\alpha}\right\rfloor,\qquad
 j_0=\max\left(J,\min\left(\left\lfloor\frac{H-P}{a}\right\rfloor,G-J\right)\right).
$$
Use $j_0\le j<j_0+J$. As $w\ge20J$ this gives $J\le j<G$. The identity $a/(2-\alpha)=\mu-1$ implies $|P+aj-H|\ll J$ throughout this index range, including near either endpoint. For each good $j$ put
$$
 A=\lfloor\log_2(z'/Y)+j\alpha\rfloor,\quad
 y=z'3^j2^{-A},\quad R=A-2j.
$$
The lower bound $R\ge w-C_*-t-(2-\alpha)j-1\ge3J-C_*-1$ leaves enough room for initial halvings.

Route from the seed $u$ of (3) to the class $2^{-R}v\bmod 3^g$. For each endpoint $v'$ set $m=2^R v'$ and $n_0=r+2^t(m-v)/3^g$. Then $m\equiv v\bmod3^g$ and
$$
           0<n_0-z=(z+E)\left(\frac{u-\eta}{y}-1\right)<W/4 .
$$
All $D$ consecutive starts from $n_0$ fit because $D\le2^J=o(W)$, with the same unit-interval margin for rounding real anchors as before. They remain above 1 until their merger since $X/2^t>1$. The path from $m$ to $u>4$ cannot have hit 1 earlier. Hence the common first-arrival time for all chosen routes at this index is
$$
 \begin{aligned}
 h_j&=t+g+R+3j+\tau(u)\\
    &=\log_2(z+E)+a(g+j)-\log_2 y+\tau(u)\\
    &=P+a(g+j)+O(\sqrt M).
 \end{aligned}
$$
In particular $|h_j-H|\ll J$. Distinct routed endpoints give distinct anchors in one residue modulo $2^t$, separated by at least $D$. Their number is at least $\exp(c_2 J)$ uniformly for $j\ge J$, since $g\log 3\le J\log(4/3)/4$ and the logarithmic factor $\frac12\log j$ is $o(j)$.

At least a fixed positive fraction of the $J$ indices are good. A fixed integer time can arise at only $O(\sqrt M)$ of them by the last display, since $g$ is fixed. Retain one index for each distinct time. This proves the stronger claim on the number, length and disjointness of the runs. It also proves (2) for the earliest target $H=P$.

## 4. The lower bound when the window is large

Here is a small refinement of the [sliding-window lower bound](CollatzWindowFront.md) to make its error depend on $M$ instead of $L$. If no member arrives by $P$, there is nothing to prove. For a successful member $z=n+i$ arriving by $P$ use its first shortcut time $t$ with slope $\lambda_t=3^{g_t}/2^t\le 1/W$, where $g_t$ counts the odd inputs. Such a time exists since the final value is 1 and $z>W$. We have $w\le t\le P$ and $1/(2W)<\lambda_t\le1/W$. For each of the $O(M)$ possible $t$ the count $g_t$ is uniquely determined, since slopes for successive counts differ by a factor of 3.

At this first crossing the affine intercept is at most $g_t/2$. Indeed the sum of the ratios of the final slope to the slopes after each odd step, multiplied by $1/2$, gives the intercept, and each ratio is at most 1 by the record property. Also $g_t\le P-t\le\mu M$. Thus the endpoint has form
$$
             y=\lfloor\lambda_t n\rfloor+e,\quad
               0\le e\ll M,\qquad 2^{M-1}<y\le 3\cdot2^M .
$$
There are only $O(M^2)$ candidate maps, each with at most $2W+1$ preimages per endpoint. Apply [Weaver's first-passage theorem](https://rstation.ai/problems/collatz/papers/191/v2) on $[1,\lceil4\cdot2^M\rceil]$ with reserve $B=C\log_2 M$. For $C$ large enough the fraction of exceptional endpoints is $O_A(M^{-A-3})$ for any prescribed fixed $A>0$. At the others, the first descent below the strict threshold $y2^{-d}$ at $d=\log_2 y-B-2$ takes at least $\mu M-O_A(\sqrt{M\log M})$ ordinary steps, and is necessary to reach 1. The candidate count and preimage bound therefore exclude at most $O_A(X M^{-A})$ anchors. Adding the initial $t+g_t\ge w$ proves the lower half of (2).

The conclusions concern almost all windows. No bound $O(X^{-\lambda/100})$ on the missed fraction at a fixed polynomial width $X^\lambda$ follows from the $o(1)$ rotation estimate alone.
