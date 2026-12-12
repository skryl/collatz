# Earliest Collatz descent in a sliding window

Let $C$ be the ordinary Collatz map and $T$ its shortcut version, so $C(n)=3n+1$ and $T(n)=(3n+1)/2$ at an odd input, and both maps halve an even input. For real $H\ge1$ and positive integer $W$ define
$$
 F_n(W,H)=\min_{0\le i<W}\min\{j\ge0:C^j(n+i)\le H\},
$$
where $i,j$ are integers and an empty minimum is infinity. The window succeeds as soon as **one** member reaches the target height. Write
$$
 L=\log_2 X,\quad U=\log_2(X/H),\quad a=\log_2 W,\quad
 \alpha=\log_2 3,\quad D=1-\alpha/2,\quad
 \mu=\frac{3}{2D}=7.2282625189\ldots ,
$$
and define the predicted earliest time
$$
        P_X(W,H)=U+(\mu-1)(U-a)_+,\qquad y_+=\max(y,0).
$$

## Uniform window theorem

For every fixed $A>0$, there are constants $K_A,C_A>0$ such that, outside $O_A(X/L^A)$ integer anchors $n\in[X,2X)$, the following inequalities hold **simultaneously for all** integer $1\le W\le X$ and the indicated real target heights:
$$
\begin{aligned}
 F_n(W,H)&\ge P_X(W,H)-C_A\sqrt{L\log_2 L} &&(1\le H\le X),\\
 F_n(W,H)&\le P_X(W,H)+C_A\sqrt{L\log_2 L} &&(L^{K_A}\le H\le X).
\end{aligned}
$$
The lower bound includes the first visit to 1. The upper bound in this theorem reaches a growing threshold. A separate positive-density statement about actual first visits to 1 appears below.

For $H=X^\theta$ and $W=\lfloor X^\beta\rfloor$ with $0\le\theta,\beta\le1$, the predicted time divided by $L$ is
$$
    1-\theta+(\mu-1)(1-\theta-\beta)_+ + O(1/L).
$$
The first $\min(a,U)$ bits of descent can be obtained by choosing a multiple of a power of two in the window. When descent is needed beyond that, the entire window incurs, to leading order, the usual ordinary-clock cost $\mu$ per remaining bit.

The scalar input is Weaver's first-passage theorem for single starts in a translated interval. We also use the first crossing of the slope in Weaver's earlier block argument. The additional step is to count all possible images of **any successful member** of a window by its crossing time and a short integer displacement. The estimates below are paper proofs. [Weaver, paper 191 v2, Theorem 1](https://rstation.ai/problems/collatz/papers/191/v2) · [Weaver, paper 124, equations (7)–(10)](https://rstation.ai/problems/collatz/papers/124)

## Scalar input

Write $\sigma_y(d)$ for the first ordinary time below the strict threshold $y2^{-d}$. Paper 191, Theorem 1 gives absolute $c,C_0,C_1,B_0>0$ and the following estimate in every interval containing $N$ consecutive positive integers. Set $L_N=\log_2 N$. For all sufficiently large $N$ and $B_0\le B\le L_N/2$, except for at most
$$
                   C_0 N L_N^3\,2^{-c B}
$$
sources $y$, uniformly for $0\le d\le L_N-B-1$ one has
$$
                 |\sigma_y(d)-\mu d|\le C_1\sqrt{L_N B}.
$$
One exceptional set works for all the displayed depths.

## Lower bound for any member

Take the dyadic widths $W=2^a$ with $0\le a\le\lceil L\rceil$ first. Put $Y=X/W$, $M=\log_2 Y=L-a$, and $B=b_A\log_2 L$ with $b_A$ sufficiently large. The trivial bound $F_n(W,H)\ge U$ holds because an ordinary step decreases height by at most a factor two. If $M<2B+10$ or $H\ge Y/2$, then $(U-a)_+$ is at most $2B+10$ or at most one, respectively. The trivial bound suffices in those cases. Also, an arrival taking more than $8L$ steps already satisfies the claim.

Assume now $M\ge2B+10$, $H<Y/2$, and some input $x=n+i$ reaches at most $H$ within $8L$ ordinary steps. Let $s_j$ be its count of odd inputs through $j$ shortcut steps and let $\lambda_j=3^{s_j}/2^j$. The affine formula gives $T^j(x)\ge\lambda_j x$. Since an intermediate unaccelerated odd step increases the value, the first descent to this height occurs at a shortcut endpoint. Thus there is a first $t$ at which $\lambda_t\le1/W$, and that time is reached before the descent to $H$. We include $t=0$ for $W=1$. At a positive crossing the final step halves, so
$$
            \frac1{2W}<\lambda_t\le\frac1W,\qquad t\le8L .
$$
The interval for the slope permits at most one integer $s_t$ at fixed $t$, because successive possibilities differ by a factor three. At a crossing the slope is a record minimum. With $\epsilon_j$ denoting the odd indicator of the $j$th shortcut input, numbered from one,
$$
 T^t(x)=\lambda_t x+\frac12\sum_{j=1}^t\epsilon_j
               \frac{\lambda_t}{\lambda_j}.
$$
The added term lies in $[0,t/2]$. Consequently the actual endpoint has the form
$$
             y=\lfloor\lambda_t n\rfloor+e,\qquad
                  0\le e\le t+3,\qquad Y/2<y\le3Y .
$$
Here $\lambda_t i<1$, $n<2X$, and $Y$ dominates $L$ by the choice of $b_A$. The elapsed ordinary time is $t+s_t\ge a$.

There are $O(L^2)$ candidate maps $n\mapsto\lfloor\lambda_t n\rfloor+e$ for the entire window. Each integer output has at most $2W+1$ preimages under each map. Apply the scalar theorem on $[1,N]$, $N=\lceil4Y\rceil$, so $L_N=M+O(1)$ and $B\le L_N/2$. Even when the successful offset depends arbitrarily on $n$, the number of anchors for which a candidate endpoint is exceptional is at most
$$
          O(L^2)\,(2W+1)\,O(NL_N^3 2^{-cB})
                       =O(XL^5 2^{-cB}).
$$
The argument counts preimages of the exceptional set before selecting the offset.

For $y>H$, set
$$
 d=\max\{0,\min(\log_2(y/H)-1,\,L_N-B-1)\}.
$$
The strict threshold $y2^{-d}$ exceeds $H$, and $d\ge M-\log_2 H-O(B+1)$, since $y>Y/2$. Thus the time from $y$ to at most $H$ is at least $\mu(M-\log_2 H)-O(\sqrt{LB})$. Adding the prefix proves the lower bound.

## Upper bound for a growing target

Take $K_A$ sufficiently large, for instance $K_A=2b_A+20$. If $\lceil U\rceil+2\le a$, choose a multiple of $2^{\lceil U\rceil+2}$ in the window. Dividing by this power leaves at most $2H/4+1\le H$ for large $X$, so at most $U+3$ steps suffice. Otherwise $a<U+3$ and $H\ge L^{K_A}$ imply $M\ge2B+10$ for large $X$.

Choose the first multiple $m=W\lceil n/W\rceil$ in the window. After $a$ halvings its state is $y=\lceil n/W\rceil\in[Y,3Y]$. Its preimage count is at most $W$. With the same scalar theorem, at most $O(XL^3 2^{-cB})$ anchors have a bad representative. If $y\le H$ the $a$ steps suffice. Otherwise $d=\log_2(y/H)$ satisfies $0<d\le L_N-B-1$ because $H\ge L^{K_A}$. The time to a value at most $H$ is bounded above by the strict passage time, giving at most
$$
         a+\mu\log_2(y/H)+O(\sqrt{LB})
                \le P_X(W,H)+O(\sqrt{LB})
$$
steps in total, using $\log_2 y=M+O(1)$.

Finally there are $O(L)$ dyadic widths, so the combined exceptional count is $O(XL^6 2^{-cB})$. Choose $b_A>\max(2,(A+7)/c)$. For an arbitrary integer width, use the next larger dyadic width for the lower bound and the next smaller one for the upper bound. Changing $a$ by at most one changes the prediction by at most $\mu-1$. This proves the uniform theorem including all intermediate targets.

## A sharp exponent for the appearance of fast starts

Fix $1<v<\mu$ and write
$$
                 \beta_v=\frac{\mu-v}{\mu-1}.
$$
For each fixed $0\le\beta<\beta_v$, a vanishing fraction of width-$\lfloor X^\beta\rfloor$ windows anchored in $[X,2X)$ contains any $m$ with ordinary first-hit time $\tau(m)\le v\log_2 m$. Indeed the lower theorem for $H=1$ gives a gap of order $L$ above this deadline, as $\log_2 m=L+O(1)$. The exceptional fraction is $O_A(L^{-A})$ for every fixed $A$. A power-saving form follows in the appendix.

Conversely fix $\beta_v<\beta<1$ and take $W=\lfloor X^\beta\rfloor$, $a'=\lfloor\log_2 W\rfloor$. The first multiple of $2^{a'}$ in each window is $m=2^{a'}y$ with $y=\lceil n/2^{a'}\rceil$. Up to endpoint errors the quotient is uniform on $[Y',2Y')$ with $Y'=X/2^{a'}\to\infty$. Write $h$ for the natural density of the basin of 1. On the ordinary fixed-target clock law, a fraction $h-o(1)$ of these quotients first hits 1 by $(\mu+\varepsilon)\log_2 Y'$ for every fixed $\varepsilon>0$. The actual clock of $m$ is $a'+\tau(y)$. Choosing $\varepsilon$ sufficiently small therefore gives at least $h-o(1)$ of all anchors with a qualifying start. The positive lower bound for $h$ is a separate input. [Leen, Section 7.2, first visits to a fixed target](https://doi.org/10.5281/zenodo.23268759) · [Mazur, Theorem 1.1](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)

At $\beta=\beta_v$ the same representative yields at least $h/2-o(1)$, since the difference between its available deadline and $\mu\log_2 Y'$ is bounded. More generally, put $\log_2 W=\beta_v L+z\sqrt L+O(1)$ for fixed real $z$. Then the lower limit of the fraction of windows containing a fast visitor is at least
$$
           h\,\Phi\!\left(
              \frac{(\mu-1)z}{\sigma\sqrt{1-\beta_v}}\right),
 \qquad \sigma^2=\frac{2(\log 6)^2\log 2}{(\log(4/3))^3},
$$
where logs inside the formula for $\sigma^2$ are natural and $\Phi$ is the standard normal distribution function. This is a lower estimate from one representative. The full distribution of the minimum over all members is a separate question.

| Deadline $v\log_2 m$ | Critical width exponent $\beta_v$ |
|---:|---:|
| $1.1\log_2 m$ | 0.98394416 |
| $2.6\log_2 m$ | 0.74310653 |
| $4\log_2 m$ | 0.51832473 |
| $6\log_2 m$ | 0.19720789 |
| $7\log_2 m$ | 0.03664947 |

In particular, at the $1.1\log_2 m$ deadline the obstruction extends from the previous width $X^{0.82}$ to every fixed power below $X^{0.98394415\ldots}$. At any subpower width the same obstruction holds for **every** fixed deadline coefficient below $\mu$. Later visits to 1 are unrestricted. [Earlier inverse-tree estimate](CollatzFastWindowBarrier.md)

## Appendix. An explicit power saving for the early side

Here is an elementary proof of the one-sided power estimate. It uses the record-time counting strategy of paper 191 and the exact parity-word correspondence. It requires no clock distribution or basin-density input.

First consider integer starts $y\in[2^m,6\cdot2^m]$ for real $m\to\infty$ and let $B$ satisfy $10\log_2 m\le B\le m$. Put
$$
 r=\alpha/2,\quad C_*=\frac{1+1/\alpha}{1-\sqrt r},\qquad
 \gamma_*=\frac{2(D/\alpha)^2}{\log 2},
$$
where $\log 2$ is natural. We claim that, except for $O(2^m m^4 2^{-\gamma_*B})$ starts,
$$
             \tau(y)\ge \mu m-C_*\sqrt{mB}-1. \tag{1}
$$
It suffices to consider starts hitting 1 by $8m$ ordinary steps. Along a trajectory let $d_j=j-\alpha s_j$ be its multiplier depth. A hit requires crossing depth $m$, since $T^j(y)\ge y2^{-d_j}$. Write $m_i=r^i m$ and take the successive first crossings of deterministic depths $m-m_i$, starting at time zero. At each crossing the depth overshoots by strictly less than one, and its slope is a record minimum.

At a crossing with $m_i>B$, fix the elapsed shortcut time $t\le8m$. There is at most one possible count and hence one slope $\lambda$, with
$$
              2^{m_i-m-1}<\lambda\le2^{m_i-m}.
$$
The state is $\lambda y+F$ with $0\le F\le t/2$. Its possible values span $O(2^m\lambda)$ because $2^{m_i}\gg m$. An individual value has $O(m/\lambda)$ preimages among the starting integers. For $1\le k\le m_i-1$ a specified next $k$-bit parity word corresponds to one residue of the state modulo $2^k$. The number of states with that residue is $O(2^m\lambda/2^k)$, since $2^k\le2^m\lambda$. Thus at most $O(m\,2^m/2^k)$ starting integers can realize the word at that crossing and time. This direct count allows arbitrary dependence between the starting value and the crossing.

If the next depth is reached in $k<m_i-\sqrt{Bm_i}$ shortcut steps, then $k\ge1$ for large $m$ because the depth increment $D m_i$ exceeds one. The next word has at most
$$
     \frac{k-Dm_i+1}{\alpha}
         <\frac k2-\frac{D\sqrt{B m_i}-1}{\alpha}
$$
odd inputs. The fraction of such words among all $2^k$ words is at most
$$
 \exp\!\left(-\frac{2(D\sqrt{B m_i}-1)^2}{\alpha^2 k}\right)
       \ll 2^{-\gamma_* B}
$$
by the binomial Hoeffding bound, using $k\le m_i$ and $B\le m_i$. Summing over the $O(m^3)$ triples $(i,t,k)$ and using the word count proves the claimed exceptional bound. The exact parity-word correspondence follows by induction: the two extensions of a source residue modulo $2^k$ change the state by an odd amount after $k$ steps, so they realize opposite next bits. [Record-time counting in paper 191, Section 2](https://rstation.ai/problems/collatz/papers/191/v2)

The total number of shortcut steps to the first depth-$m$ crossing is consequently at least
$$
 \sum_{i\ge0}(m_i-\sqrt{B m_i})
       =\frac mD-\frac{\sqrt{Bm}}{1-\sqrt r}.
$$
For $m_i\le B$ the terms are nonpositive and the inequality uses only nonnegative durations. At the first crossing of $m$ its depth is less than $m+1$, so its ordinary time is at least $(1+1/\alpha)$ times its shortcut time minus $(m+1)/\alpha$. This proves (1).

For $0\le\beta<\beta_v$ set $\Delta=\mu-v-(\mu-1)\beta>0$ and $W=\lfloor X^\beta\rfloor$. Apply (1) with $m=\log_2(X/(2W))$ to all the candidate endpoints of the lower-bound proof. At a fast arrival their remaining ordinary budget is at most $vL-a+O(1)=\mu m-\Delta L+O(1)$. Choose $\sqrt{mB}=(\Delta L-\sqrt L)/C_*$. This is admissible eventually because $\Delta/(1-\beta)\le\mu-1<C_*$. With $O(L^2)$ candidate maps and $O(W)$ preimages per output, the **fraction** of qualifying anchors is at most
$$
 X^{-\frac{\gamma_*}{C_*^2}\frac{\Delta^2}{1-\beta}+o(1)},
 \qquad \frac{\gamma_*}{C_*^2}=0.00022413175\ldots .
$$
For example, at $v=1.1$ and $\beta=0.98$ the exceptional fraction is $O(X^{-0.000006})$. The explicit exponents are small, and this asymptotic proof gives no practical cutoff in $X$.
