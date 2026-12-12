# Sharp odd counts in every interval after deletions

[Fixed inverse cost in Lean](CollatzForcedPaths.md) · [Inverse multiplicity](CollatzCriticalProbes.md) · [Earlier bounds](CollatzStrideBound.md)

This paper argument uses the **uniform** inverse entropy estimate. It gives the sharp exponent for the minimum number of high counts over translated intervals in a range of times. It also determines the best possible maximum odd count at a particular observation time after arbitrary deletions. No assumption on convergence is used.

Write $T(2n)=n,\ T(2n+1)=3n+2$. Let $N_t(x)$ count odd inputs up to shortcut time $t$, excluding the state at time $t$ itself. Use $\tau(x)$ for the first shortcut visit to 1, allowing infinity, and put $P_t(x)=N_{\min(t,\tau(x))}(x)$. Write $a=\log_2 D$, $\alpha=\log_2 3$, $d=1-\alpha/2$, and denote binary entropy in bits by $H_2$. The [inverse constant](CollatzFiniteSlope.md) is $\kappa=1.64179412\ldots$.

## 1. A sharp exponent at a prescribed time

Take positive integers $D\to\infty$ and integers $t,j$ depending on $D$ with
$$
 \frac{t}{a}\to C>0,\qquad \frac jt\to p\in[1/2,1/\kappa),
 \qquad L=D\,3^j2^{-t}\to\infty .
$$
Thus $C(1-\alpha p)\le1$. Put $b=1-C(1-H_2(p))$. For $I=[n,n+D)$ with $n$ a positive integer, consider
$$
 \begin{aligned}
 A(I)&=\#\{x\in I\mid x\bmod 3\ne0,\ \tau(x)>t,\ N_t(x)=j,\ T^t x\ge5\},\\
 B(I)&=\#\{x\in I\mid P_t(x)\ge j\},\qquad
 B^*(I)=\#\{x\in I\mid N_t(x)\ge j\}.
 \end{aligned}
$$

**Theorem 1.** Each of $\min_n A(I),\min_n B(I),\min_n B^*(I)$ is $D^{b+o(1)}$. More precisely, for every fixed $\epsilon>0$, every sufficiently large $D$ and every $I$, there are $\gg L$ distinct terminal sites, **each** with at least
$$
                   2^{\,tH_2(p)-\alpha j-\epsilon t}                 \tag{1}
$$
preimages counted in $A(I)$. These sites include all integers coprime to three in an interval of length $L-O_\epsilon(1)$.

**Proof.** Write $\lambda=3^j2^{-t}$. The [inverse family](CollatzCriticalProbes.md) in §2, equation (5), gives the following for any fixed $\sigma>\kappa$ and sufficiently small $\delta>0$. There is a length $r$ such that from every source $y$ coprime to three there are at least
$$
       2^{r(\sigma H_2(1/\sigma)-\alpha-\delta)}
$$
legal inverse words of $r$ odd moves, staying coprime to three, with total shortcut cost in $[(\sigma-\delta)r,(\sigma+\delta)r]$. Decrease the tolerance there to account for the different logarithm base.

Choose $\sigma$ just below $1/p$ and then $\delta$ small, so
$$
 \kappa<\sigma-\delta,\quad \sigma+\delta<1/p,\quad
 p\big(\sigma H_2(1/\sigma)-\delta\big)>H_2(p)-\epsilon/2.
$$
From the terminal site $y$ concatenate $\lfloor j/r\rfloor$ such blocks. Finish with $j\bmod r$ legal moves, each of cost at most four by the [unit step](../formal/Collatz/CarryRoots.lean). For all sufficiently large $D$ the total is at most $t$ by the strict inequality on $\sigma+\delta$. Pad with inverse doublings to exactly $t$ steps. This preserves the unit condition. Different words give distinct starts since the reversed parity string recovers the $j$ gaps by reading up to the $j$-th one. The count is at least (1), by the choice of $\sigma,\delta$ and $j/t\to p$.

If $s_i$ is the total cost through the $i$-th odd move in reverse order, the resulting start satisfies
$$
      x=\lambda^{-1}(y-F),\qquad F=\sum_{i=1}^j 3^{i-1}2^{-s_i}.
$$
Each complete block multiplies the remaining contribution by at most $2^{-r(\sigma-\delta-\alpha)}<1$. Each block and the last partial block have bounded length, so $F\le K$ uniformly. Take every unit $y$ in
$$
               [\lambda n+K+5,\ \lambda(n+D)).
$$
All constructed $x$ lie in $I$, and $y\ge5$ excludes visits to the cycle through time $t$. This proves the assertion on sites. Multiplying (1) by their number gives the required lower exponent because $\log_2 L=a+\alpha j-t$. Also $A(I)\le B(I)\le B^*(I)$.

Average $B^*(I)$ over a complete residue period $2^t$ of the anchor. The [parity bijection](../formal/Collatz/Parity.lean) gives mean $D\Pr(\mathrm{Bin}(t,1/2)\ge j)$, at most $D^{b+o(1)}$ by the binomial entropy bound for $p>1/2$ and the trivial bound for $p=1/2$. This proves all three upper bounds. In fact, if the anchor is uniform modulo $2^t$, all three logarithms divided by $\log D$ converge in probability to $b$, by Markov's inequality and the uniform lower bound.

## 2. Deleting a power of the interval

Put
$$
 E(u)=(1+\alpha u)H_2\!\left(\frac{u}{1+\alpha u}\right)-\alpha u,
 \qquad u_{\rm peak}=\frac1{2d},\qquad U=\frac1{\kappa-\alpha}.
$$
The [entropy calculation](CollatzCriticalProbes.md) shows $E$ decreases strictly from 1 to 0 on $[u_{\rm peak},U]$. For $0\le\theta<1$ let $u_\theta$ denote the unique solution there of $E(u_\theta)=\theta$ and write $C_\theta=1+\alpha u_\theta$. Thus $u_{0}=U$.

**Theorem 2.** From any interval $I$ of $D$ consecutive positive integers remove at most $D^{\theta+o(1)}$ starts, leaving $S$. There are distinct $x,y\in S$ such that, uniformly in the initial location and deletions,

* if $T^i x=T^i y$ or $T^i x=1$, then $i\ge(C_\theta-o(1))a$ and $N_i(x)\ge(u_\theta-o(1))a$,
* if the two ordinary iterates agree at time $l$ or the ordinary iterate of $x$ equals 1, then $l\ge(C_\theta+u_\theta-o(1))a$.

Thus the odd bound holds for a balanced merger of the surviving starts and for the worst first visit even with different deadlines. The same $x,y$ work for all the displayed conclusions.

**Proof.** Fix $u_{\rm peak}<u<u_\theta$. Take $j=\lfloor ua\rfloor$ and $t=\lfloor a+\alpha j-\sqrt a\rfloor$. Then $L\to\infty$ and $p=u/(1+\alpha u)<1/\kappa$. The exponent in (1) divided by $a$ tends to $E(u)-\epsilon(1+\alpha u)$. Choose $\epsilon$ so this exceeds $\theta$. At least two distinct terminal sites each retain a preimage, no matter which starts were removed. Both paths have elapsed shortcut time $t$, odd count $j$ and ordinary time $t+j$. Their endpoints are different and exceed four. Earlier equality under either map would persist, and an earlier visit to 1 would stay in the cycle. Let $u\uparrow u_\theta$, taking a diagonal sequence of choices, to obtain the stated bounds.

## 3. Sharpness for the observed odd count

Take $t_D=\lfloor C_\theta a\rfloor$ and an integer deletion budget $0\le m_D<D$ with $\log(1+m_D)/\log D\to\theta$. Then
$$
  \min_{n\ge1}\ \min_{\substack{S\subseteq[n,n+D)\\ |S|\ge D-m_D}}
     \max_{x\in S} P_{t_D}(x)=(u_\theta+o(1))a.                    \tag{2}
$$
The same holds with $N_{t_D}$ in place of $P_{t_D}$.

Indeed the preceding proof uses $t<t_D$ for each fixed $u<u_\theta$ and some surviving start has already had $j$ odd inputs before reaching 1. This gives both lower bounds. Fix small $\epsilon>0$ and average the number of starts with $N_{t_D}(x)\ge(u_\theta+\epsilon)a$ over the binary period. Its exponent in base $D$ is bounded above by
$$
       1-C_\theta\left(1-H_2((u_\theta+\epsilon)/C_\theta)\right)<\theta.
$$
Here $u_\theta/C_\theta>1/2$ and equality in the exponent holds at $\epsilon=0$. At $\theta>0$ some anchor therefore has fewer than $m_D$ such starts. At $\theta=0$ the mean tends to zero, so some anchor has none. Discarding them proves (2).

The last argument bounds the number of odd inputs by the observation time. It gives no guarantee that the remaining paths have already merged or reached 1.
