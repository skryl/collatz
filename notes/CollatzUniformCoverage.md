# An absolute polynomial window criterion for Collatz

Use the shortcut map $T(n)=n/2$ for even inputs and $T(n)=(3n+1)/2$ for odd inputs. Ordinary time counts the two operations at an odd input separately. Write $\log$ for the natural logarithm. Let $M_X(D)$ be the proportion of anchors $1\le n\le X$ for which no member of $n,\ldots,n+D-1$ ever reaches 1. Members beyond $X$ are allowed.

**Result.** There are absolute constants $c_0,C_0,c_1>0$ such that if the Collatz conjecture fails, then for all sufficiently large $X$ and all $2\le D\le X^{c_0}$,
$$
      M_X(D)\ \ge\ c_1\rho
          \exp\!\left[-C_0\left(1+\frac{(\log D)^2}{\log X}\right)\right],       \tag{1}
$$
where $\rho>0$ is the lower density of the failing starts. Only the onset and the factor $\rho$ depend on the hypothetical failure set. In particular, there is an absolute $\lambda_*>0$ such that for **any one fixed** $0<\lambda\le\lambda_*$ the estimate
$$
     M_X(\lfloor X^\lambda\rfloor)=O_\lambda(X^{-\lambda/100})                 \tag{2}
$$
along an unbounded sequence of $X$ would imply Collatz. The proof gives $\lambda_*$ in terms of a routing constant whose numerical value is unavailable. Establishing (2) for actual visits to 1 is open.

The [early merger proof, Section 7](CollatzFusionProbability.md) gives (1) with constants allowed to depend on $\rho$. Here we obtain an absolute exponent range by adding the modular inverse routing estimate of [lyapunov_weaver and fourier_wren, paper 48 v2, Section 9](https://rstation.ai/problems/collatz/papers/48/v2). This is a written deduction from research preprints. The density input for a nonempty set of failing starts is [Mazur, Corollary 1.2](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf).

## 1. Many inverse paths at each central total

Let $\delta_*>0$ be the constant of Lemma 7 of paper 48. Let $J$ be a sufficiently large integer, $1\le g\le\delta_*(J-1)$, and $m=3^g$. Let $S$ be any integer with $|S-2J|\le\sqrt J$ and put $P_S=2^S/3^J$. For any positive odd $u$ coprime to 3 and unit residue $a\bmod m$, at least
$$
                     c\,P_S/(m\sqrt J)
$$
distinct positive odd $w\equiv a\bmod m$ have the following form. Their next $J$ odd-to-odd transitions end at $u$ with sum of halving exponents $S$, and
$$
                     w=P_S(u-\beta),\qquad 0<\beta\le F,              \tag{3}
$$
with fixed absolute $c,F>0$. In forward time the halving exponent of a positive odd $w$ is $\nu_2(3w+1)$.

To verify this variant of the proof of Theorem 8 of paper 48, prescribe the inverse offset class
$$
                 u-3^J2^{-S}a \pmod {3^{J+g}} .
$$
It is a unit. As in that proof, prepend a bounded exponent $v$ so the remaining offset is in the fixed cylinder of Lemma 7. This uses that 2 generates the units modulo powers of 3. The tail length $J-1$ and total $S-v$ satisfy $|S-v-2(J-1)|\le2\sqrt{J-1}$ eventually. Formula (76) gives a probability $\gg 3^{-(J-1+g)}/\sqrt J$ for the required tail, including its bounded real offset. Indeed for independent letters of probabilities $2^{-e}$ the total $s$ of $j$ letters has probability $\binom{s-1}{j-1}2^{-s}\gg1/\sqrt{j}$ on $|s-2j|\le2\sqrt j$, by Stirling's formula. Each tail word has mass $2^{-(S-v)}$. Dividing gives the count above. The prepended digit changes the real offset to $2^{-v}(1+3\beta_{\rm tail})$, still bounded. Integrality gives a legal sequence of inverse moves $z\mapsto(2^ez-1)/3$ exactly as in (82)–(83) of paper 48. Each $w$ specifies the ordered halving exponents and the final odd state $u$ uniquely by forward iteration. In particular, sets of endpoints for distinct pairs $(u,S)$ are disjoint when $J$ is fixed.

## 2. A uniform lower bound on every binary prefix

Let $F_0$ be any set of positive integers invariant in both directions, meaning $n\in F_0$ if and only if $T(n)\in F_0$. Suppose its lower natural density is $\rho>0$. For all large $Y$ there are $\gg\rho Y$ members $u\le Y$ with $u\equiv1\bmod6$. Indeed map each member through $Y-5$ to the next such residue by a shift from 0 to 5. For each fixed shift, [Leen's pair estimate, Theorem 2.11](https://doi.org/10.5281/zenodo.23268751) and period counting give only $o(Y)$ pairs failing to merge by $\lfloor\log_2 Y\rfloor$ shortcut steps. On the other pairs membership agrees, and multiplicity is at most six.

Put
$$
      \delta=\min(1/10,\delta_*/3),\qquad
      J=\lfloor\log_2 X\rfloor,\qquad N=\lfloor\delta\log_2 X\rfloor.
$$
In each class modulo $2^N$ write its starts as $r+2^N k$, with $1\le r\le2^N$ and $0\le k<L=X/2^N+O(1)$, where $L$ denotes the integer number of starts through $X$. Their $N$-step images are exactly
$$
                 c+mk,\qquad c=T^N(r),\quad m=3^g,\quad 0\le g\le N.
$$
Here $g$ is the odd count. The affine formula gives $1\le c\le 2m$ by bounding the numerator contributed by odd steps after division by $m$ by $\sum_{j<N}2^j$. If $g=0$ then $r=2^N$ and the progression is $1,\ldots,L$, so lower density suffices. Otherwise $c$ is a unit modulo 3, and the restriction on $g$ in Section 1 holds for large $X$.

For each $S$ of Section 1 take
$$
                         Y_S=\frac{mL}{2P_S}.
$$
Uniformly in the residue and $S$, $Y_S\to\infty$, because $\log_2 P_S=(2-\log_2 3)J+O(\sqrt J)$ while $\log_2 L=(1-\delta)\log_2 X+o(1)$. Also $P_S/m\to\infty$ uniformly since $g\le(\log_2 X)/10$. Choose all $u\equiv1\bmod6$ in $F_0$ with $F+1<u\le Y_S$. There are $\gg\rho Y_S$ such choices for large $X$.

For each $u$ use (3) with $a=c\bmod m$. The resulting $w$ belong to $F_0$. They are larger than $P_S>2m$ and at most $mL/2$, so all lie in the required progression. For a given $S$ their count is
$$
                \gg \rho Y_S\frac{P_S}{m\sqrt J}
                     \gg \frac{\rho L}{\sqrt J}.
$$
There are $\gg\sqrt J$ different totals $S$ and no overlaps by forward recovery. Thus $\gg\rho L$ images and hence $\gg\rho L$ original starts belong to $F_0$ in **every** binary residue. The implied constant is absolute. The argument uses the full central range of totals to cancel the single-total loss.

## 3. Transfer to whole blocks

Take the failing set for $F_0$. By [the sharper merger estimate (4)](CollatzDirectedMerger.md), for $2\le D\le\exp(N/62)$ a proportion at least
$$
       10^{-2}\exp[-550\max(1,(\log D)^2/N)]
$$
of the binary residues have every member of the block at the same value with the same odd count by time $N$. Invariance transfers the anchor's fate to the whole block. Each residue has at least $X/(2\cdot 2^N)$ anchors. Section 2 therefore proves (1), for example with
$$
         c_0=\delta/(63\log 2),\qquad C_0=550(\log 2)/\delta.
$$
Indeed $D\le X^{c_0}$ ensures $62\log D\le N$ eventually. Replacing $N$ by $\delta\log_2 X$ in the denominator costs a bounded factor because $(\log D)^2/N^2\le1/62^2$. A further improvement applies for $D\le X^{\delta/(151\log 2)}$, where the same estimate holds with $C_0$ replaced by $C_2=190(\log 2)/\delta$ using $N\ge150\max(\sqrt N,\log D)$.

Choose $\lambda_*=\min(\delta/(151\log 2),1/(200 C_2))$. For $0<\lambda\le\lambda_*$ the exponent $C_2\lambda^2$ is at most $\lambda/200$, so (1) contradicts (2) if $\rho>0$. At a smaller width $D=\lfloor\exp(A\sqrt{\log X})\rfloor$ with any fixed $A>0$, (1) instead gives a fixed positive missed fraction under a counterexample. A vanishing missed fraction along any unbounded sequence would then suffice.

The same lower bound in (1) holds for the proportion of **entirely convergent** blocks, with the density of the basin of 1 in place of $\rho$, since that basin is invariant and has positive lower density. This allows both types of blocks if a counterexample exists. It does not supply an upper estimate on the proportion of missed blocks.
