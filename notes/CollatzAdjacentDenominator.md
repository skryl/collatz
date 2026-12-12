# Using two successive denominators to locate fast Collatz runs

Let $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. Let $\tau(n)$ be the first time $C$ reaches 1, with value infinity on failure. Write
$$
 L=\log_2 X,\qquad \alpha=\log_2 3,\qquad a=1+\alpha,
 \qquad \delta=0.17,\qquad \kappa=10^{-10}.
$$
Unmarked logarithms are natural.

**Result.** There are absolute $b,c,A,c_*>0$ with the following properties. For a large parameter $B$ put $H=\kappa B$, and let $q\le H<Q$ be successive continued-fraction denominators of $\alpha$. Define
$$
 D=
 \begin{cases}
 \max(q^{1+\delta},Q),& Q\le c_* H q^\delta,\\
 q^{1+\delta},& Q>c_* H q^\delta.
 \end{cases}
$$
The interval $(X,X+AX/D]$ contains pairwise disjoint runs of $\lfloor\exp(b\sqrt B)\rfloor$ consecutive integers with one common first-arrival time across all their members. The following two conclusions hold.

| Choice of $B$ | Range | Number of runs at least | Common time at most |
|---|---|---:|---:|
| $B=K$ | Every sufficiently large integer $K$ and every $X\ge 2^{3K}$ | $2^{cK}$ | $L+K$ |
| $B=L$ | Every sufficiently large real $X$ | $X^{0.17830184}$ | $1.1L$ |

This is a paper argument using the [seed selection with power 1.17](CollatzPowerWindowRefinement.md), the [merger and modular routing estimates, Section 4](CollatzPowerWindows.md), and, in the second row, the [finite word count, Sections 1 and 3](CollatzFastCount.md). It inherits the cited research assumptions behind seed selection, fusion and routing. The independent finite certificate for a whole octave does not by itself imply this shorter-window result.

## Exponents valid at every large scale

Suppose $\|m\alpha\|\gg m^{-\nu}$ for all positive integers $m$, with $\nu\ge 2$, where $\|\cdot\|$ is distance to the nearest integer. Then $Q\ll q^\nu$ since $\|q\alpha\|<1/Q$. If $Q\le c_*H q^\delta$, we have $D\ge Q>\kappa B$. Otherwise $q^{\nu-\delta}\gg B$, hence $D\gg B^{(1+\delta)/(\nu-\delta)}$. Since this last exponent is below 1, both rows admit interval length
$$
                 O\left(X/B^{(1+\delta)/(\nu-\delta)}\right).
$$
[Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362) gives $\nu=4.116201$, so the exponent is
$$
 \frac{1.17}{4.116201-0.17}=\frac{1170000}{3946201}
      =0.2964876852446\ldots .
$$
Using [Chudnovsky's preprint, Theorem 11.1](https://arxiv.org/abs/2610.28079) gives every fixed $\nu>2$, and hence every fixed positive exponent strictly below
$$
                   \frac{1.17}{2-0.17}=\frac{39}{61}
                       =0.6393442622950\ldots .
$$
In particular the second row uses these powers of $\log_2 X$ without any subsequence restriction. Both rows also retain the length $O(X/B^{1.17})$ whenever $q\asymp B$, including infinitely many scales.

## 1. Moving a phase by multiples of the smaller denominator

The seed estimate supplies an octave with $Y\asymp q^{1+\delta}$. For every $x'>0$ and nonnegative integer $s$, one can choose an integer $J_0$ among the $q$ consecutive integers beginning at $\lceil 5H/4\rceil$ so that
$$
 A_0=\left\lfloor\log_2(x'/Y)+(s+1+J_0)\alpha\right\rfloor,
 \qquad y=x'3^{s+1+J_0}2^{-A_0}
$$
satisfy $Y\le y<2Y$ and there is an integer $u\equiv1\bmod 6$ with
$$
              F+1<u-y<F+30,\qquad \tau(u)=O(\log Y).
$$
Here $F>0$ is the fixed routing bound. This is the arbitrary-phase assertion in [Sections 1–5 of the seed proof](CollatzExplicitPowerWindows.md) with the [refined parameters](CollatzPowerWindowRefinement.md). Consequently, for some absolute $C_0\ge1$,
$$
 \Delta=\log_2(u/y),\qquad
 C_0^{-1}q^{-1-\delta}\le\Delta\le C_0q^{-1-\delta}.
$$
Set $c_*=1/(8C_0)$. We claim there are integers $J,A_1$ with
$$
 H\le J<5H/2,\qquad y_*=x'3^{s+1+J}2^{-A_1},
 \qquad \xi=\log_2(u/y_*)\asymp 1/D,\qquad \xi>0.
 \tag{1}
$$
In particular $y\le y_*<u$ and $y_*\asymp Y$. We use an unwrapped real logarithm for this adjustment, so a crossing of an octave boundary is harmless.

Keep $J=J_0,A_1=A_0$ if $Q>c_*Hq^\delta$ or $\Delta\le2/Q$. In either case $\xi=\Delta$ has the required bounds. Otherwise let $p/q$ be the convergent and put
$$
 T=|q\alpha-p|,\qquad \eta=\operatorname{sgn}(q\alpha-p),
 \qquad j=\left\lfloor\frac{\Delta-1/Q}{T}\right\rfloor .
$$
The continued-fraction inequalities $1/(Q+q)<T<1/Q$ imply
$$
 0\le jq\le \Delta q(Q+q)\le 2C_0 Q/q^\delta\le H/4 .
$$
Take $J=J_0+\eta jq$, $A_1=A_0+\eta jp$. This increases $\log_2 y$ by $\eta j(q\alpha-p)=jT$. Thus
$$
 1/Q\le \xi=\Delta-jT<1/Q+T<2/Q,\qquad \xi\le\Delta.
$$
These inequalities give (1) since $D=\max(q^{1+\delta},Q)$ in this case. Also $5H/4\le J_0<9H/4$, so either sign of the displacement is allowed. This uses the **same** seed $u$ throughout. The new real target can be much closer to $u$ than one unit, which makes suppression of the inverse-path errors essential.

## 2. Keeping inverse-path errors below the new precision

Choose $d=\lfloor\exp(b\sqrt B)\rfloor$. Use the counted merger from [Section 4 of the power-window proof](CollatzPowerWindows.md). With $T_C$ denoting the shortcut map which halves $3n+1$ immediately at odd inputs, we have
$$
 T_C^t(r+2^t k+i)=v+3^g k\qquad(0\le i<d,\ k\ge0),
$$
with common odd count $g$, $0\le r<2^t$, $1\le g\le t$, $3\nmid v$, and $2^t v=3^g(r+E)$ for $0\le E<2^t$. Write $M=3^g$ and $x'=M(X+E)/2^t$. Since $t\ll(1+\log d)^2$, we can choose $b$ so small that
$$
 t\le H\min\left(1,\frac{\delta_*}{2},
                      \frac{\log(4/3)}{4\log 3}\right)
$$
eventually, where $\delta_*$ is the modular routing constant. In the first row take $s=0$. In the second row set
$$
 \epsilon=10^{-8},\qquad
 \ell=\left\lfloor\sqrt{\frac{(1-\epsilon)L}{10a}}\right\rfloor,
 \qquad s=\ell^2 .
$$
Apply (1) with these $x',s$. All the resulting phase choices are common to the family.

An admissible inverse move on an odd positive unit $z$ modulo 3 is $I_e(z)=(2^ez-1)/3$ for a positive integer $e$ with $2^ez\equiv4,7\bmod9$. It gives another odd unit and the forward ordinary duration back to $z$ is $e+1$. Start at $u$ and take one such move with
$$
                 \lceil3\sqrt B\rceil\le e_0\le\lceil3\sqrt B\rceil+5 .
$$
This exists because 2 generates the units modulo 9. Next append an empty word for the first row, or all words from [Section 3 of the finite count](CollatzFastCount.md) for the second. Denote by $S$ the sum of the valuation exponents in these $s$ additional moves. In both cases $S+s=11as+O(\sqrt B)$.

For every resulting odd endpoint $w$ we have, uniformly,
$$
 w=2^{e_0+S}3^{-(s+1)}u(1-\theta_w),\qquad
 \theta_w+1/w\ll 2^{-\sqrt B},\qquad \theta_w\ge0.
$$
Indeed, the first move gives a value at least $2^{3\sqrt B-2}$, with relative loss $1/(2^{e_0}u)$. In the second row the remaining moves come in blocks of $\ell\le\sqrt B$ moves of ordinary duration at least $28\ell$. Each step from an odd unit $z>1$ gives at least $z/2$. Thus from a block start at least $2^{3\sqrt B-2}$ the intermediate values are at least $2^{2\sqrt B-2}$. Each inverse move has relative loss $1/(2^ez)$, so the block gains at least $(28-a)\ell-O(\ell 2^{-2\sqrt B})$ in its base-two logarithm. This is positive, maintaining the bound at the next block start. The losses sum to $O((s+1)2^{-2\sqrt B})$.

For each word put $R=A_1-2J-e_0-S$. By (1) and the duration estimate,
$$
 R\ge L-t-(2-\alpha)J-10as-O(\sqrt B+\log B).
$$
This is positive for large $B$. In the first row $L\ge3B$ and $s=0$. In the second $10as\le(1-\epsilon)L$ and $t+(2-\alpha)J\le 3.5\kappa L<\epsilon L$.

By the [fixed-total modular routing estimate](CollatzPowerWindows.md), since $g\le\delta_*(J-1)$, there are
$$
                 \gg (4/3)^J/(3^g\sqrt J)
$$
distinct admissible inverse endpoints $w'=(4/3)^J(w-\beta)$ with $0<\beta\le F$ and $w'\equiv2^{-R}v\bmod M$, of ordinary duration $3J$ back to $w$. Keep all of them in the first row and one per word in the second. For every chosen endpoint set $m=2^R w'$. Then $m\equiv v\bmod M$ and
$$
 \frac m{x'}=2^\xi(1-\theta_w)(1-\beta/w).
$$
Since $D\le H^{1+\delta}$, both losses are $o(1/D)$. Thus $0<m/x'-1\ll1/D$. This margin is why the extra first inverse move was included even in the first row.

## 3. Size, spacing and first arrival

The anchor $n=r+2^t(m-v)/M$ satisfies $0<n-X=(X+E)(m/x'-1)\ll X/D$. All $d$ members fit after increasing $A$, since $d=o(X/D)$. The odd part $w'$ of $m$ recovers every inverse valuation, by taking the next $J+s+1$ forward odd-to-odd steps. Distinct selected words therefore give distinct $m$, even when $R$ varies. All anchors lie in the same residue modulo $2^t$, and $d\le 2^t$ since starts $r$ and $r+2^t$ have different endpoints at time $t$. This proves disjointness.

In the first row the logarithm of the routing multiplicity is at least $J\log(4/3)-g\log3-O(\log B)\gg B$. In the second row the number of words retained is at least $2^{\Lambda L-O(\sqrt L)}$, with the certified constant
$$
 \Lambda=(1-10^{-8})\left[
 1.1\log_2(1/0.96355)+0.1\log_6(0.99999865/0.11777964)
 \right]=0.1783018484892\ldots>0.17830184 .
$$
This count is uniform in the odd unit at which the words start.

The merger stays above 1 by $X/2^t>1$, and no path leading to $u>4$ can have reached the cycle through 1 earlier. The first-arrival time for every selected member is therefore
$$
 \begin{aligned}
 h&=t+g+R+3J+e_0+1+S+s+\tau(u)\\
  &=\log_2(X+E)+a(g+J+s+1)-\log_2 y_*+\tau(u).
 \end{aligned}
$$
It is independent of the selected word. We have $g+J\le3.5\kappa B$, $\tau(u)=O(\log B)$ and $\log_2(X+E)=L+o(1)$. In the first row these give $h\le L+K$. In the second row $as\le(1-\epsilon)L/10$ and
$$
          3.5a\kappa=9.0473687525\ldots\times10^{-10}
                         <\epsilon/10=10^{-9}.
$$
This leaves a positive linear margin for all remaining terms, giving $h\le1.1L$. The argument proves the stated fast-run estimates and leaves universal convergence open.
