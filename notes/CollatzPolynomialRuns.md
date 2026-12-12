# Polynomial-length Collatz runs sharing a first arrival

Let $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. Write $\tau(n)$ for the first time $C$ reaches 1, allowing infinity. Put $L=\log_2 X$, $\alpha=\log_2 3$, $a=1+\alpha=\log_2 6$. Unmarked logarithms are natural.

**Application.** There are absolute $A,\gamma>0$ such that for every sufficiently large real $X$ the interval
$$
              (X,\ X+AX/(\log X)^{0.296}]
$$
contains at least $X^{0.178301915}$ pairwise disjoint runs of $\lfloor X^\gamma\rfloor$ consecutive integers. Every integer in every selected run has **the same** first-arrival time $h\le1.1\log_2 X$. Section 5 includes an additional factor $X^{670\gamma}$.

The change in run length comes from a positive probability of merging a block of $d$ starts in $O(\log d)$ shortcut steps. The original word count gives at least $X^{0.17830184}$ runs. The stronger count uses a depth-10 certificate and a smaller time reserve. These are deductions from the estimates stated below, including research preprints and the companion fusion argument. This note does not establish universal convergence.

## 1. A logarithmic minimum time for balanced fusion

Write $T(n)=C(n)$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. Balanced fusion at time $t$ means that all $d$ consecutive starts have both the same $T^t$ value and the same number of odd inputs during the $t$ steps. It depends only on the anchor modulo $2^t$. Indeed, for each member, raising the anchor by $2^t k$ leaves the parity word unchanged and increases the endpoint by $3^g k$ if the word has $g$ odd inputs.

Use the [fusion probability estimate (1)](CollatzFusionProbability.md) in the following form. For all large $t$ and $2\le d\le \exp(t/250)$, the proportion of anchor residues that yield balanced fusion is at least
$$
                    \frac1{100}\exp\!\left[-3600\max(1,(\log d)^2/t)\right]>0.
$$
For the main application only positivity is needed. This estimate uses the [scalar pair analysis of Leen](https://doi.org/10.5281/zenodo.23268751). It gives a balanced block of $\lfloor\exp(t/250)\rfloor$ starts without the density, seed or modular routing estimates below.

Let $t_{\min}(d)$ be the least such time over all positive anchors. For all sufficiently large $d$,
$$
         \lceil\log_2 d\rceil\le t_{\min}(d)\le\lceil250\log d\rceil .
$$
The lower bound follows because a block longer than $2^t$ contains two starts differing by $2^t$, whose endpoints differ by $3^g>0$. The upper bound uses the displayed positive proportion. Thus the minimum time has order $\log d$. The [directed merger estimate](CollatzDirectedMerger.md) and [stride bound](CollatzStrideBound.md) sharpen the time bounds to $(8.637683\ldots-o(1))\log_2 d$ and $\lceil 62\log d\rceil$. The application below uses longer prefixes to count many residues.

Fix a successful residue $0\le r<2^t$, using $T(0)=0$ when evaluating a representative. Then
$$
 T^t(r+2^t k+i)=v+3^g k\qquad(0\le i<d,\ k\ge0),\qquad v=T^t(r).
 \tag{1}
$$
Here $1\le g\le t$ since two consecutive inputs cannot both start with an even step. Also $3\nmid v$ because an odd step makes the result a unit modulo 3 and even steps preserve that property. Put $M=3^g$. Iterating the affine formulas gives
$$
  2^t v=M(r+E),\qquad
  E=\sum_{0\le j<t:\ T^j(r)\ {\rm odd}}\frac{2^j}{3^{g_{j+1}}}
       \in[0,2^t),\qquad x'=\frac{M(X+E)}{2^t},
$$
where $g_j$ counts odd inputs among steps $0,\ldots,j-1$. For any integer $m>x'$ congruent to $v$ modulo $M$, when $X>2^t$ the anchor
$$
       n=r+2^t(m-v)/M,\qquad n-X=(X+E)(m/x'-1)
       \tag{2}
$$
is above $X$ and the entire block reaches $m$ after $t+g$ ordinary steps.

## 2. Two versions with a prescribed clock budget

Fix $0<\kappa\le10^{-10}$. For each large $B$ set $H=\kappa B$, and let $q\le H<Q$ be consecutive continued-fraction denominators of $\alpha$. With $\delta=0.17$ and an absolute $c_*>0$ from the phase estimate below define
$$
 D=
 \begin{cases}
 \max(q^{1+\delta},Q),& Q\le c_* Hq^\delta,\\
 q^{1+\delta},& Q>c_* Hq^\delta .
 \end{cases}
$$
There are constants $b,c,A>0$ for which the interval $(X,X+AX/D]$ contains the following disjoint runs, each of length $d=\lfloor\exp(bB)\rfloor$. All selected members share an ordinary first-arrival time.

* If $B=K$ is any sufficiently large integer and $X\ge2^{3K}$, there are at least $2^{cK}$ runs and the time is at most $L+K$.
* If $B=L$ and $X$ is sufficiently large, there are at least $X^{0.17830184}$ runs and the time is at most $1.1L$. Taking $\kappa=10^{-12}$ gives at least $X^{0.17830185}$ runs with the original word estimate and $X^{0.178301915}$ with the refinement in Section 5. Here $d=\lfloor X^\gamma\rfloor$ with $\gamma=b/\log 2$.

These statements retain the single-denominator windows $O(X/q^{1.17})$, hence also $O(X/q^{1.059})$. They apply at every sufficiently large scale. Indeed, if $\|m\alpha\|\gg m^{-\nu}$ with $\nu\ge2$, then $Q\ll q^\nu$. In the first case of the definition $D\ge Q>H$, and in the second $q^{\nu-\delta}\gg H$. Consequently
$$
            D\gg B^{1.17/(\nu-0.17)}.
$$
[Bondareva, Luchin and Salikhov, Theorem 1](https://www.chebsbornik.ru/jour/article/download/422/362) gives $\nu=4.116201$, hence exponent $0.2964876852\ldots$. This proves the width in the application once the two versions are established. Assuming [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079), every fixed exponent smaller than $39/61$ is available. Along infinitely many scales $q\asymp B$ the exponent is $1.17$.

## 3. Inputs and parameter choices

An odd unit here is a positive odd integer coprime to 3. The inverse move $I_e(z)=(2^ez-1)/3$ is admissible for $e\ge1$ with $2^ez\equiv4,7\bmod9$. It gives another odd unit and takes $e+1$ ordinary steps to reverse.

**Routing.** For any odd unit $w$, any unit class modulo $3^g$ and large $J$ with $1\le g\le\delta_*(J-1)$, there are
$$
       \gg (4/3)^J/(3^g\sqrt J)
$$
distinct odd endpoints $w'=(4/3)^J(w-\beta)$ in that class with $0<\beta\le F$, obtained by $J$ inverse moves whose exponents sum to $2J$. The positive constants $F,\delta_*$ are absolute. This is the bounded-offset construction of [lyapunov_weaver and fourier_wren, paper 48 v2, Section 9, Lemma 7 and proof of Theorem 8](https://rstation.ai/problems/collatz/papers/48/v2). The conversion of the fixed-total probability in (76) to a count is detailed in [the original power-window argument, Section 4](CollatzPowerWindows.md).

Use (1) with $t=\lceil1000\log d\rceil$. This longer prefix gives room to count many successful residues in Section 5. Choose
$$
  0<b<\frac{\kappa}{2000}
      \min\left(1,\frac{\delta_*}{2},\frac{\log(4/3)}{4\log 3}\right).
$$
Then for large $B$,
$$
 t\le H\min\left(1,\frac{\delta_*}{2},\frac{\log(4/3)}{4\log 3}\right).
 \tag{3}
$$
The factor of two absorbs rounding. This choice explains why the polynomial length exponent remains unspecified. It depends on the permitted routing depth.

**Words.** For the first version take $s=0$ and the empty word. For the second put
$$
 \epsilon=100\kappa,\qquad
 \ell=\left\lfloor\sqrt{\frac{(1-\epsilon)L}{10a}}\right\rfloor,
 \qquad s=\ell^2 .
$$
At every odd unit the [finite word estimate, Sections 1 and 3](CollatzFastCount.md) supplies at least $2^{(1-\epsilon)\Lambda_0 L-O(\sqrt L)}$ admissible words of $s$ moves. Each has total exponent $S$ with $S+s=11as+O(\sqrt L)$, and each consists of $\ell$ blocks of $\ell$ moves, each block taking at least $28\ell$ ordinary steps to reverse. The constant is
$$
 \Lambda_0=1.1\log_2(1/0.96355)
       +0.1\log_6(0.99999865/0.11777964)
       =0.1783018502722287\ldots .
$$
Changing $\epsilon$ only changes the number and length of the blocks. The two admissible duration intervals and all the [rational certificate inequalities](../checks/verify_fast_count.py) stay fixed. In fact the mass estimate in that proof gives log count at least $10as\Lambda_0-O(\ell)$, and $10as=(1-\epsilon)L+O(\sqrt L)$.

**Phase.** Apply [the adjacent-denominator estimate, Section 1](CollatzAdjacentDenominator.md) to $x'$ in (2) and the chosen $s$. There are integers $J,A_1$ and an odd unit $u>4$ such that
$$
 H\le J<5H/2,\qquad y_*=x'3^{s+1+J}2^{-A_1}\asymp q^{1.17},
 \quad \xi=\log_2(u/y_*)\asymp 1/D,\quad \xi>0,\quad
 \tau(u)=O(\log B).
 \tag{4}
$$
For clarity, [seed selection, Sections 1–5](CollatzExplicitPowerWindows.md) with the [mean-square refinement](CollatzPowerWindowRefinement.md) first gives $J_0$ in the $q$ consecutive integers beginning at $\lceil5H/4\rceil$ and an integer $A_0$ with $y=x'3^{s+1+J_0}2^{-A_0}\asymp q^{1.17}$ and $F+1<u-y<F+30$. These sections use [Mazur's fast-start density](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/) and [Leen's pair estimate](https://doi.org/10.5281/zenodo.23268751). The earlier large-block synchronization theorem is unnecessary here.

Write $\Delta=\log_2(u/y)\asymp q^{-1.17}$ and $\Delta\le C_1q^{-1.17}$ with $C_1\ge1$. Choose $c_*=1/(8C_1)$. Keep $J_0,A_0$ unless $Q\le c_*Hq^{0.17}$ and $\Delta>2/Q$. In that case write $p/q$ for the convergent and move $(J_0,A_0)$ by
$$
 \operatorname{sgn}(q\alpha-p)\left\lfloor
             \frac{\Delta-1/Q}{|q\alpha-p|}\right\rfloor(q,p).
$$
Since $1/(Q+q)<|q\alpha-p|<1/Q$, the new error lies in $[1/Q,2/Q)$ and the change in $J$ is at most $2C_1 Q/q^{0.17}\le H/4$. This proves (4), including when no change is needed. All parameters in (4) are common to the selected words.

## 4. From a single fused residue to many disjoint runs

Start at $u$ with a single admissible inverse move of exponent $e_0$ between $\lceil3\sqrt B\rceil$ and $\lceil3\sqrt B\rceil+5$, possible since 2 generates the units modulo 9. Append the words specified above. Their endpoints are
$$
 w=2^{e_0+S}3^{-(s+1)}u(1-\theta_w),
 \qquad 0\le\theta_w,\qquad \theta_w+1/w\ll 2^{-\sqrt B}.
$$
Indeed the first move gives height at least $2^{3\sqrt B-2}$. Every inverse step at an odd unit greater than 1 gives at least half the input. Thus throughout a block of $\ell\le\sqrt B$ steps the height remains at least $2^{2\sqrt B-2}$ if the block starts above the first bound. The block increases the base-two logarithm by at least $(28-a)\ell-O(\ell 2^{-2\sqrt B})>0$. Induction proves the height bound. The sum of the relative losses $1/(2^ez)$ at successive inputs $z$ is $O((s+1)2^{-2\sqrt B})$.

For each word set $R=A_1-2J-e_0-S$. From (4) and $x'\ge X2^{-t}$,
$$
    R\ge L-t-(2-\alpha)J-10as-O(\sqrt B+\log B)>0.
$$
For $B=K$, use $L\ge3K$ and $s=0$. For $B=L$ use $10as\le(1-\epsilon)L$ and $t+(2-\alpha)J\le3.5\kappa L<\epsilon L$.

Route from $w$ for $J$ inverse moves to the class $2^{-R}v\bmod M$. The depth requirement holds by (3). Keep every available endpoint in the first version and one per word in the second. Then $m=2^R w'$ is congruent to $v$ modulo $M$ and
$$
        m/x'=2^\xi(1-\theta_w)(1-\beta/w).
$$
As $D\le H^{1.17}$, both losses are $o(1/D)$, so $0<m/x'-1\ll 1/D$. Formula (2) gives $0<n-X\ll X/D$. The **whole** run fits after increasing $A$, since $d\le 2^t\le 2^{\kappa B}=o(X/D)$ and $E<2^t$.

The odd part of $m$ is $w'$. Its first $J+s+1$ forward odd-to-odd valuations recover the inverse exponents uniquely, even if $R$ varies. Distinct endpoints or words therefore give distinct anchors. As the anchors all equal $r$ modulo $2^t$, their separation is at least $2^t\ge d$. The runs are disjoint.

In the first version the natural logarithm of the count is at least $J\log(4/3)-g\log3-O(\log B)\gg B$ by (3). In the second version the exponent $(1-\epsilon)\Lambda_0$ is at least $0.1783018484892\ldots$ for $\kappa\le10^{-10}$ and equals $0.1783018502543\ldots$ for $\kappa=10^{-12}$. The strict margins absorb the $O(\sqrt L)$ loss. The decimals can be checked by summing the first 150 terms of $\log x=2\sum_{k\ge0}z^{2k+1}/(2k+1)$ with $z=(x-1)/(x+1)$ and bounding the tail by $2|z|^{301}/(301(1-z^2))$. More generally, any fixed exponent less than $\Lambda_0$ follows with a sufficiently small fixed $\kappa$.

Every path stays above 1 through the merger since $X/2^t>1$. No path leading to $u>4$ can previously have reached the cycle through 1. The exact first arrival is therefore
$$
 \begin{aligned}
 h &= t+g+R+3J+e_0+1+S+s+\tau(u)\\
   &= \log_2(X+E)+a(g+J+s+1)-\log_2 y_*+\tau(u).
 \end{aligned}
$$
It is independent of the word and route. Here $\log_2(X+E)=L+o(1)$, $g+J\le3.5\kappa B$, and the seed cost is $O(\log B)$. For $B=K$ this gives $h\le L+K$. For $B=L$, use $as\le(1-\epsilon)L/10$ and $3.5a\kappa<10\kappa=\epsilon/10$ to get $h\le1.1L$.

## 5. Refined word count and many merger residues

Take $\kappa=10^{-12}$, $\epsilon=10^{-10}$ and the same $b$ as in Section 3. Use the [depth-10 word certificate](CollatzFastCountRefinement.md) with
$$
 z_0=0.96354966,\qquad r_0=\frac{3(1-z_0)(1-8\cdot10^{-9})}{z_0^2},
 \qquad m_0=0.99999993.
$$
For the same $\ell$ and $s=\ell^2$, the certificate supplies at least $2^{\Lambda L-O(\sqrt L)}$ words from every odd unit, where
$$
 \Lambda=(1-10^{-10})\left[
  1.1\log_2(1/z_0)+0.1\log_6(m_0/r_0)\right]
   =0.1783019152811306\ldots .
$$
Their ordinary durations satisfy $|S+s-11as|\le0.05\ell$, and every block has duration at least $28\ell$. Thus both the lower bound for $R$ and the height estimate in Section 4 hold unchanged. Only the count increases. The strict margin over $0.178301915$ absorbs the $O(\sqrt L)$ loss and also gives the intermediate exponent $0.178301901$.

**Many residues.** All these run counts may be multiplied by $\exp(670bB)$. With $t=\lceil1000\log d\rceil$, the number of successful residues is at least
$$
             2^t\exp(-0.0036t)/100
$$
for large $B$, since $t/10^6\ge1$ eventually. Greedily choose a subset separated cyclically by at least $d$ modulo $2^t$. Each choice rules out at most $2d-1$ residues, including itself. Perform the construction separately for each retained residue. The resulting runs are disjoint across residues by the cyclic separation. The bounds are uniform in the residue because the phase estimate allows arbitrary $x'$ and the word and routing estimates hold at every odd unit.

Within each residue there is one clock, which can vary with the residue. Every clock is at least $L$ since $C(n)\ge n/2$ and all starts exceed $X$. Thus there are only $O(B)$ possible clocks in either version, even when $L$ is much larger than $K$. One clock therefore retains at least
$$
       \exp\!\left[(\log 2-0.0036-0.001)t-O(\log B)\right]
                 \ge \exp(670bB)
$$
residues because $t=1000bB+O(1)$ and $\log 2-0.0046>0.67$. This yields the extra factor.

## 6. Size of the polynomial exponent

The application with the extra factor supplies at least $X^{0.178301915+670\gamma}\lfloor X^\gamma\rfloor$ individual fast starts. The [depth-10 upper bound](CollatzFastCountRefinement.md) and [tilted-tree comparison, Section 5](CollatzFastCount.md) give upper exponents $0.1783019193$ and, using [Garcia-Labiad's preprint](https://doi.org/10.5281/zenodo.24295035), $0.178301918759\ldots+o(1)$ for these starts. The latter requires $671\gamma\le 0.000000003759\ldots$ for the strengthened multiplicity. Our choice $b<10^{-12}/2000$ gives $\gamma<7.3\times10^{-16}$, with a possible further restriction from $\delta_*$. The proof establishes a positive exponent without claiming an optimal value or a practical threshold.
