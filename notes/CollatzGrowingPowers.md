# A larger range of window exponents

Use [Growing powers](CollatzGrowing.md), GP, with its notation and its inputs, and the operator theorem in [Sparse deformation](CollatzSparseDeformation.md), SD. All results below are paper arguments.

**Theorem.** Both location statements of GP hold with
$$
               B=\exp(.048\sqrt{\log\log\log X}).                  \tag{1}
$$
Both density and clock theorems in [Logarithmic intervals](CollatzLogIntervals.md) hold when
$$
         1\le M/N\le
             (\log N)^{\exp(.048\sqrt{\log\log\log N})}.             \tag{2}
$$
Here all unmarked logs are natural.

The proof follows GP with a new balance between the loss in supremum and the number of Fourier frequencies. We specify the estimates that change, to include the dependence on the growing exponent.

## 1. Parameters of the groups

Use
$$
                  B_*=3\exp(.048\sqrt{\log\log J})
$$
in GP §1. For $y\le\log_2 J$ the original fixed-exponent statement suffices. Otherwise use GP's $\zeta,\rho,T_0,r(t)$, block lengths $k_i$ and groups, and $\eta$, unchanged. In particular
$$
    \rho=c_0 B_*^{-3}/20,\qquad
            \log(1/\rho)\le .144\sqrt{\log y}+O(1).
$$
The rotation estimate still holds with these parameters since $5 B_*<(\log J)^{1/3}$ eventually.

Each block in GP uses a full operator application from SD §1. For block $i$ in group $j$ take
$$
  \delta=\rho^{1.01},\quad
  b_i=\lceil\rho^{-4-5.1j}\rceil,\qquad
  m_i=\lfloor k_i/b_i\rfloor,\qquad u_i=\delta^4 m_i .             \tag{3}
$$
The number of groups is at most
$\log(1/\rho)/[-\log(1-.999 d)]+O(1)$, as before. Thus uniformly
$$
 \log b_i\le
       \left(\frac{5.1\cdot .144^2}{-\log(1-.999d)}+o(1)\right)\log y
                                  \le .47\log y .
$$
Here $-\log(1-.999 d)>.23$. Since $\rho=y^{-o(1)}$ and $k_i\gg\rho y$, we have
$$
             u_i\ge y^{.52},\qquad
        \delta^{-4} b_i+\log(2+k_i)=o(u_i).
$$
The length in steps of the SD operator will be $b_i m_i$.

## 2. Operator bounds

In SD take the acceptance test consisting solely of the group suffix inequalities there with $S=c_0' u_i/2$, where $c_0'$ is the constant bounding $S/u_i$ there. The number of rejected residues, divided by the period, is $O(m_i 2^{-S})$. Therefore the resulting operator $G$ also approximates the **unrestricted** exact operator of that length with error $e^{-c u_i}$ in all the testing norms of GP (4), after reducing the absolute constant $c>0$.

Indeed on every odd progression conditioning on the low $b_i m_i$ bits gives exactly the rejection rate. On the remaining bits the stride is odd, so the extra norm cost is at most the square root of that rate. Append the leftover $k_i-b_i m_i$ steps as an exact operator on the right. Their testing norm cost is one. The resulting operator $G_i$ thus obeys
$$
 \|G_i\|_{\infty\to\infty}\le e^{C m_i},\qquad
 \|U_{k_i}-G_i\|_{v-k_i\to v}\le e^{-c u_i},\qquad
                 \|G_i\|_{v-k_i\to v}\le 1+e^{-c u_i}
                    \qquad(v\ge k_i).
$$
That leftover adds at most $O(b_i)$ to the logarithm of the branch count by GP §2. The total over all blocks of these logarithmic bounds is
$$
       O\left(\sum_i(\delta k_i+m_i\log(2b_i)+b_i)\right)=o(\rho y),
$$
since $\log(2b_i)/b_i\ll\rho^4\log(1/\rho)$ and there are $O(1/\rho)$ blocks.

In place of GP (3) the two bounds on cumulative supremum costs are
$$
    \sum_i m_i\ll \rho^4 y,\qquad
       \sum_{\ell\text{ in groups after }j} m_\ell
                    \ll \rho^{5.1} y/b_i=o(u_i)
                         \qquad(i\text{ in group }j).
$$
For the last estimate use $u_i\gg\rho^{5.04}y/b_i$. In particular all estimates remain uniform through the last group.

## 3. Sampling and the two applications

Use GP §§2–3 with $a_i k_i$ replaced by $c u_i/\log 2$. Indeed the product over the rest of the current group in testing norms is bounded by two and the later supremum loss is at most $e^{o(u_i)}$, proving GP (5). Both the frequency count of $E_i$ and its supremum obey the same bounds $2^{3\rho y}$ and $2^{\rho y}$, respectively. Thus GP (6) holds with this change in the exponent. On the bad event in GP §3 the total supremum cost $\exp(O(\rho^4 y))$ is absorbed by the probability $O_e(2^{-c_2\rho^3 y})$. The other errors, including the sum of the GP dyadic estimates over all blocks, give the claimed sampling theorem with error $O_e(2^{-\sqrt y})$ since $u_i\ge y^{.52}$. This includes angular interval restrictions.

Finally in (1) the two lengths $J$ are each comparable to $\log X$, and in (2) they are comparable to $\sqrt{\log N}$ as in GP §4. In both cases
$\sqrt{\log\log J}$ differs by $o(1)$ from the square-root expression in the displayed power. Therefore $\log Y/\log J\le(2+o(1))B_*/3$ in both applications, while $\log Y$ is still negligible compared with $\sqrt{\log X}$ or $\sqrt{\log N}$ respectively. GP §4 now proves the theorem.
