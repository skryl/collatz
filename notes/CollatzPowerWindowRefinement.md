# Fast Collatz runs in intervals of relative length $O(q^{-1.17})$

For the ordinary Collatz map, an odd input maps to $3n+1$ and an even one to $n/2$. All logarithms without subscripts are natural.

**Theorem.** There are absolute constants $b,c,\kappa,A>0$ such that for every sufficiently large integer $K$ and all real $X\ge2^{3K}$, the following holds. Let $q$ be the largest continued-fraction denominator of $\log_2 3$ at most $\kappa K$. The interval
$$
                (X,\ X+AX/q^{1.17}]
$$
contains at least $2^{cK}$ disjoint runs of $\lfloor\exp(b\sqrt K)\rfloor$ consecutive integers. All integers in all the selected runs first reach 1 at the same ordinary time $h\le \log_2 X+K$.

The relative length is $O(K^{-1.17})$ along infinitely many budgets, by taking $K=\lceil q_0/\kappa\rceil$ along convergent denominators $q_0$. The 2018 linear-form estimate gives relative length $O(K^{-0.284})$ at every sufficiently large budget, since $1.17/4.116201=0.284242\ldots$. Under Chudnovsky's preprint this improves to $O_a(K^{-a})$ for each fixed $0<a<0.585$. These deductions use the continued-fraction comparison in the companion proof. [2018 linear-form estimate](https://www.chebsbornik.ru/jour/article/download/422/362) · [Chudnovsky, Theorem 11.1](https://arxiv.org/abs/2610.28079)

The argument supplements the [proof with denominator exponent 1.059](CollatzExplicitPowerWindows.md). All section and equation references below refer to that note. It draws on Mazur's fast-start density, Leen's pair estimate, Jivatmanx's synchronization theorem, and the modular routing lemma of lyapunov_weaver and fourier_wren, as detailed there. The new estimate controls the mean square of the Fourier sums over the small frequency range that detects a set of residues. It avoids a factor corresponding to summing the absolute errors for every individual residue. This is a written proof relying on the cited research results.

## Parameter choices

Use the following parameters in place of those in the companion proof:
$$
 U=q^{1.17},\qquad H=\lfloor q^{0.1705}\rfloor,\qquad
 t_0=\lceil7\log H\rceil,\qquad P=2^{t_0}\asymp q^{\gamma},
 \qquad \gamma=1.1935\log 2=0.827271\ldots .
$$
Then $W=Y/q\asymp q^{0.17}$ and $N=\lceil10H/W\rceil\asymp q^{0.0005}$. We still have $(\log2-1/7)/\log3>1/2$, $P=o(Y)$ and $W(N+1)^2/q=o(1)$, so the class-counting estimate (2) and the continuous and discrete comparisons in Sections 4 and 5 retain their margins. Indeed $\log 2-1/7-(\log 3)/2>0.00098$, $P/Y\ll q^{-0.3427}$ and $W(N+1)^2/q\ll q^{-0.829}$. The count $N$ still grows as a fixed positive power of $q$, so the factors polynomial in $\log H$ in Section 4 are harmless. In Section 3 replace individual residue estimates by an estimate for arbitrary sets of residues.

## A mean-square bound

For one of the same $1000H$ subintervals let $F_h$ be the normalized sum of $e(hy_i/P)$ over its indices. For $1\le h\le P$, the Fourier expansion and second derivative estimate in Section 3 give
$$
 |F_h|\ll \log(2q)\left(
        \sqrt{\frac{hW}{Pq}}+H\sqrt{\frac P{hqW}}
          \right)+O\left(\frac{hW}{Pq}\right).
$$
The variation of $\Omega_i$ on a subinterval is $O(W/H)=O(q^{-0.0005})$. The Taylor remainder for $g(i+a_0+\lambda r_i)$ is $O(W/q)$ because the shift has absolute value at most two and $g''\ll W/q$. Its phase error after multiplying by $h/P$ is thus at most $O(q^{-0.83})$. Summing the squares gives
$$
 \sum_{h=1}^{P}|F_h|^2
 \ll \log^2(2q)\left(\frac{PW}{q}+
                \frac{H^2P\log(2P)}{qW}\right)+\frac{PW^2}{q^2}=o(1).
$$
The first two powers of $q$ before logarithms are $\gamma+0.17-1<-0.0027$ and $\gamma+2(0.1705)-1-0.17<-0.0017$. Both bounds are uniform in the location of the subinterval and the initial phase.

For any set $B$ of residues modulo $P$, let $f$ be the indicator of the union of the arcs $[r/P,(r+1)/P)$ for $r\in B$. Let $K_P$ be the nonnegative Fejér kernel on the circle of integral one, $K_P(x)=P^{-1}|\sum_{m=0}^{P-1}e(mx)|^2$. The convolution $f*K_P$ is at least $2/\pi^2$ at every point of the union, including its selected endpoints. In fact $K_P(x)\ge4P/\pi^2$ for $|x|\le1/(2P)$, and at least a one-sided interval of length $1/(2P)$ lies in the same arc. The convolution has degree less than $P$, mean $|B|/P$, and squared Fourier mass at most one by Parseval. Its sampled average differs from its mean by $o(1)$ uniformly over **all** $B$, by Cauchy's inequality and the sum of squares just proved. The conditional probability of $\lfloor y_i\rfloor\bmod P\in B$ is therefore at most
$$
                     (\pi^2/2)|B|/P+o(1).
$$

## Applying the bound to the discrete cells

For each discrete cell in Section 5 (one subinterval and a fixed integer $d$), take $B$ to be the residues $r$ for which either $|S(r)|$ is too small or that cell is unacceptable for $S(r)$, translated by $-d$ modulo $P$. The **average** of $|B|/P$ over the cells is $o(1)$: by (2) only $o(P)$ residues have small $S(r)$, and for every other residue only an $o(1)$ fraction of cells is unacceptable uniformly in $r$. Translating by $-d$ preserves the size of each set. The cells' discrete probabilities are bounded by an absolute multiple of the reciprocal of their number. Thus the total probability of a bad sample is $o(1)$. This is the only place where (3) was needed. Section 5 now supplies a fast seed within the same fixed one-sided additive margin of the selected real point. In Section 6 the only changes are $Y\asymp q^{1.17}$ and $\log Y=1.17\log q+O(1)=O(\log K)$. The halving budget $R\ge K$, the $\gg K$ lower bound on the logarithm of the multiplicity, and the common first-arrival deadline all follow with the same margins. The search distance is $O(X/Y)=O(X/q^{1.17})$ as claimed. The interval is still much wider than the short windows in the universal convergence criterion.
