# A growing exponent in the averaged coverage bound

Use [Angular outliers](CollatzAngularOutliers.md) (AO), [Tandem](CollatzTandem.md) (TT), and their cited inputs. This is a paper argument. With $x=\log_2 X$ and unmarked logarithms natural, for each fixed $\lambda>0$ we obtain
$$
        M_X(\lfloor X^\lambda\rfloor)
               \ll_{\lambda,f}
        \exp\big(-(\log x)\exp(.154\sqrt{\log\log x})\big) .         \tag{1}
$$
Here $f$ is any fixed binary invariant label of positive mean. The exponent grows beyond every fixed logarithmic power. The [sufficient estimate](CollatzCoverageRate.md) asks for a fixed power of $X$ at one sufficiently small width exponent.

The argument also gives the angular statement (8) of AO with exponent $A=\exp(.154\sqrt{\log\log J})$ at all heights between $(B+A+3)\log_2 J$ and $C_0 J$, for $B=16(A+1)$ and any fixed $C_0>0$.

## 1. Two smoothing lengths

In the proof we take
$$
     A=10\exp(.154\sqrt{\log\log J}),\qquad B=16(A+1),
     \qquad \rho=c_* B^{-3},\qquad \eta=.0002\rho
$$
for an absolute $c_*>0$ sufficiently small. For $J^{B/2}\le H\le J^B$, $L=\log_2 H$, we have
$$
       D=\log(1/\rho)\le .465\sqrt{\log L}+O(1),\qquad
       \rho=L^{-o(1)} .
$$
All the rate calculations in TT with $L$ as binary height therefore apply. In AO §1 the input RS (1) at exponent $10B$ is available with saving $O(J^{-\delta})$, $\delta\gg B^{-2}$ by RS (6). Take $c_*$ small enough that $10^5 B\rho<\delta$.

In AO (2) use the condition
$$
        \sup_v\mu\{|u-v|\le H^{1-\eta}\}\le H^{-\eta/2}.
$$
The same density increment works with $H'=2H^{1-\eta}$, since $\eta\log H\to\infty$. Keep the bound $J^A/H$ on the density and put $\nu$ equal to $\mu$ convolved with uniform measure on $[0,H^{\rho/100}]$. For $\omega=\mu,\nu$ write $\omega^+$ for a second, much wider convolution, namely the law of $u+z$ with $u\sim\omega$ and $z$ independently uniform on $[0,H^{1-3\eta}]$. All four measures satisfy the same concentration and density bounds.

In AO (3) the second line is unchanged, while the first becomes
$$
   \frac1J\sum_j\left|\mathbb E_\omega e(\xi\beta_j u)\right|
                  \ll H^{-\eta/4}
       \qquad(H^{-1+1.5\eta}\le|\xi|\le H^5).                     \tag{2}
$$
Indeed in the square estimate split at $H^{1-\eta}$, using the concentration bound inside and $1/(|\xi|H^{1-\eta})$ outside. The same bounds hold under $\omega^+$, with absolute constants for each fixed set of positive slope factors.

Keep AO (5), for which only the second line is needed. In addition uniformly in arbitrary real $x_j'$, $H^{-1+\rho/2}\le\lambda'\le H^2$ and real $\xi$,
$$
   \frac1J\sum_j\left|
      (\mathbb E_\omega-\mathbb E_{\omega^+})
            e(\xi\lfloor x_j'+\lambda'\beta_j u\rfloor)\right|
                         \ll H^{-\eta/5}.                         \tag{3}
$$
Indeed take $|\xi|\le1/2$. If $\lambda'|\xi|<H^{-1+1.5\eta}$, the shift coupling costs $O(|\xi|+H^{-1.5\eta})$, which suffices. Otherwise apply the Fejér argument of AO §2 with order $\lfloor H\rfloor$ and the estimate (2), valid for all needed nonzero frequencies after multiplying by $\lambda'$.
The logarithm in that argument is absorbed since $\eta\log H\gg(\log H)^{.99}$ eventually. The residue estimate AO (4) likewise follows with $b=\lfloor10^{-8}\rho L\rfloor$ by (2).

## 2. Transferring the label

For $x_j\ge2$ we strengthen AO (6) to
$$
    \frac1J\sum_j|(\mathbb E_\mu-\mathbb E_\nu)
                 f(\lfloor x_j+\beta_j u\rfloor)|
                                \ll 2^{-L^{.49}}.                  \tag{4}
$$
As in AO §3 all intercepts can be arbitrary. The samples are the product of a uniform $j$ and $u$ of law $\mu$ or $\nu$. Apply TT at binary height $L$, with the same groups and pairs but the shorter block length parameter $b$ just chosen. The rules for grouping and final short remainders refer to this $b$. This fixed constant change leaves the strict budgets TT (1)–(5) valid. We use $S=L^{.50}$ and the same accepted count tuples, so TT (6)–(7) hold unchanged. The actual probability of any rejection is $O(2^{-L^{.49}})$ as in TT §2, because the argument for AL (5)–(9) applies on these product laws exactly as in AO §3. Its bad probability is $O(2^{-c\rho^3 L})$ by the binomial estimate at the new $b$. Only fixed powers of $L$ and $1/\rho$ enter the union bounds.

We detail the replacement of TT (8). Consider a product from block $i$ to the end of its single group. Use approximate factors $G_l$, possibly with a first difference $U_i-G_i$ of restricted operators. Apply the product **to the orthonormal table in TT §3**, with state reduced modulo $2^{\lceil5S\rceil}$ and count kept as a separate coordinate. Denote the resulting Hilbert-valued function by $P$, and let $\omega_i=e^{-c u_i}$ if the first operator is a difference and one otherwise. For any fixed input count $l$ and any real intercepts $x_j'$,
$$
 \frac1J\sum_j\mathbb E_\omega
       \|P(\lfloor x_j'+\lambda'\beta_j u\rfloor,l)\|^2
                       \ll\omega_i^2+H^{-\eta/10}                 \tag{5}
$$
whenever $2^{r(t_i)-.0001\rho L}\le\lambda'H\le H^3$.

In fact on the wider law $\omega^+$ condition on $u$ before the final smoothing. The argument before flooring then spans a uniform interval of length
$$
            \lambda'\beta_j H^{1-3\eta}
                   \gg 2^{r(t_i)-.0007\rho L} .
$$
This exceeds the required $2^{.9991\,r(t_i)}$ since $r(t_i)\ge\rho L$. Thus TT (4) by composition and covering by complete periods of the testing length gives $O(\omega_i^2)$. To remove the wide smoothing, the table and its squared norm have exactly the common-frequency property needed in (3). In detail the input has $2^{\lceil5S\rceil}$ frequencies and TT (2) adds logarithmic branch cost $o(\rho L)$ beyond which there is at most one exact factor of length $\le b$. The total is at most $H^{10^{-7}\rho}$ frequencies, while the supremum norm is $H^{o(\rho)}$ by TT (2),(5). The absolute coefficient sum for the squared norm is therefore at most $H^{10^{-6}\rho}$ by Cesàro extraction. Use (3) term by term. The loss is below the second term of (5), proving that estimate. The terminal table is the same for all $j$.

To complete the proof of (4), take any terminal tests depending on $j$ and terminal count, bounded by one and periodic in the state with the common period $2^{\lceil2\rho L\rceil+2}$. As in AO §3 this suffices for the true expectations up to errors $O(2^{-L^{.49}})$, using TT (6)–(7) on accepted paths. Telescope as in TT §3, using exact restricted factors to the left. At the difference in block $i$ we proceed as follows.

* The accepted prefix puts the input of the current group at $\lfloor\lambda'(x_j+\beta_j u)\rfloor+s'$ for one of $O(L)$ counts determining $\lambda'$, and $|s'|\le2^{4S}$. The table norm there has second moment at most $e^{-c' u_i}$ on that event. Indeed sum (5) over the choices of count and integer shift, **before any conditioning**. The admissible scale follows from TT (6). Here $S=o(u_i)$ and $u_i=o(\eta L)$.
* By TT (7) the absolute row sum of this product is at most $2^{O(S)}$ times its table norm plus $O(e^{-L^{1.5}})$. This follows by Cauchy–Schwarz on the eligible states and counts, whose table indices are distinct, paying the negligible absolute mass outside the table also for any aliasing. If there is no further group in the pair, the remaining factors cost $e^{o(u_i)}$ in supremum by TT (3),(5), completing this term.
* Otherwise the following group starts at one of $O(L)2^{O(S)}$ candidate states and counts, each state again of the displayed form with a possibly new count and $|s'|\le 2^{6S}$. Indeed compose the two affine scalings and retain only counts satisfying TT (6) for the full prefix, exactly as in TT (11). The absolute row sum of the second group, maximized over these candidates, has second moment $e^{o(u_i)}$ as an upper bound by the same table argument and (5) with no difference, summing over all candidates. The later pairs cost $e^{o(u_i)}$ in supremum. Apply Cauchy–Schwarz to the two row sums. Absolute mass falling outside the candidate table causes a negligible error since all other supremum costs combined are $e^{O(L)}$.

This bounds each expected absolute telescoping error by $O(e^{-c''u_i})$ on either product law. The final approximate product has at most $H^{3\rho}$ common frequencies and supremum norm at most $H^\rho$, so AO (5) applies unchanged to give the desired comparison. This proves (4).

## 3. Summation

Repeat AO §4 with these $A,B$, applying (4) in place of AO (6). The shift length $H^{\rho/100}$ in the comparison of $\mu$ and $\nu$ has logarithm at least $(\log J)^{.99}$ for large $J$. Thus HP (2), used with a larger fixed exponent if needed, gives (1) of AO for every fixed $C$ above $(B+A+3)\log_2 J$, with exception $O(J^{-A})$. The constants are independent of $J$.

Use this cutoff in the iteration of AO §5. The crossover $(\log J)^{B_0}$ still works for a sufficiently large fixed $B_0$, since $A=(\log J)^{o(1)}$. The terminal uniform estimate at heights within one of $(B+A+3)\log_2 J$ now follows from TT instead of fixed-exponent AL. Indeed $B+A+3<3\exp(.155\sqrt{\log\log J})$ eventually. We thus obtain the angular bound of that section with error $O(J^{-A/2})$ for every fixed tolerance, since the fixed logarithmic powers lost to the iteration are absorbed. This includes heights through $C_0 J$ as before. For the smaller exponent in the initial statement of this note, any extra heights below this cutoff are handled directly by TT.

Finally the proof of AO §6 is unchanged. The translated-neighbor test loses $O(e^{-cy})$ at $J\asymp_\lambda y$, and each relevant octave has $J\asymp_\lambda x$, so $J^{-A/2}$ is smaller than the right hand side of (1). This proves (1).
