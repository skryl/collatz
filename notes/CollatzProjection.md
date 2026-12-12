# Simultaneous projections for the ternary Collatz fourth moment

Let $Y_n$ have the ternary law of [Ternary fourth](CollatzTernaryFourth.md), TF, with geometric gaps of parameter $p$. We sharpen its estimate (1) by using the gap correlations from [Modulation](CollatzModulation.md) at several precisions simultaneously.

For independent copies, arbitrary unit coefficients, and any target modulo $3^n$, the probability of a prescribed linear combination of four copies is
$$
                         O(3^{-n(1-\gamma)}).
$$
Here are admissible exponents.

| $p$ | $\gamma$ |
|---:|---:|
| $14/23$ | $.000108$ |
| $12/19$ | $.000515$ |
| $9/14$ | $.00155$ |
| $11/17$ | $.00210$ |

## 1. The recurrence

Retain the notation of Modulation with conditional depth $m$, autocorrelation $C$, upper bound $D\ge C(0)$, weight $w=C/D$, and $f,g$ the weighted and unweighted difference densities for the prefix of length $l=n-m$. Thus
$$
          D_n\le D\langle f,g\rangle,\qquad \|g\|_2^2=A_l,
$$
where $D_n$ denotes the primitive fourth moment, $A_n=\sum_{t=0}^n D_t$ with $D_0=1$, and we use normalized counting measure modulo $3^l$.

Choose finitely many integers
$$
                        0=i_0<i_1<\cdots<i_R<l .
$$
Let $P_j$ project onto functions of the residue modulo $3^{l-i_j}$, so $P_0$ is the identity. Take $q_0=1$ and for $j\ge1$ let
$$
                q_j\ge\mathbb E w(E_{i_j-1}-E'_{i_j-1}),
$$
using independent sums of $i_j-1$ positive geometric gaps.
As in Modulation, the same bound works with an arbitrary additional shift by autocorrelation. In the two prefixes, condition on the first $l-i_j$ gaps and additionally on the parity of the final gap for $j>0$. The residue tested by $P_j$ is known, while $i_j-1$ independent fresh gaps remain in each exponent entering $w$. Thus
$$
  0\le P_j f\le q_jP_jg,\qquad
  \|P_j f\|_2^2\le q_j\langle P_j f,P_j g\rangle,\qquad
  \|P_j g\|_2^2=A_{l-i_j}.
$$

Choose positive weights $b_j$ and define
$$
    J_j=\sum_{t\le j}b_t,\qquad K_j=1+\sum_{t\le j} b_tq_t.
$$
With $P_{R+1}=0$, the differences $Q_j=P_j-P_{j+1}$ are mutually orthogonal projections. Therefore
$$
 \begin{aligned}
  \langle f,g\rangle
    &\le \langle f,g\rangle+
           \sum_j b_j\left(q_j\langle P_j f,P_jg\rangle-\|P_jf\|_2^2\right)\\
    &= \sum_j\left(K_j\langle Q_j f,Q_jg\rangle-J_j\|Q_j f\|_2^2\right)
      \le \sum_j\frac{K_j^2}{4J_j}\|Q_jg\|_2^2 .
 \end{aligned}
$$
The final inequality completes a square separately on each band.

Take $1<\lambda\le3^\gamma$, $y_j=\lambda^{-i_j}$ and $y_{R+1}=0$. It suffices that
$$
             \sum_{j=0}^R (y_j-y_{j+1})\frac{K_j^2}{4J_j}
                        \le \frac{(\lambda-1)\lambda^{m-1}}{D}.        \tag{1}
$$
Indeed, inductively bound $D_n\le B(\lambda-1)\lambda^{n-1}$ for $n\ge1$ and $A_n\le B\lambda^n$, fixing $B\ge1$ large enough through $m+i_R$. At each later step
$$
               \|Q_j g\|_2^2\le B\lambda^l(y_j-y_{j+1})
$$
by summing the already bounded primitive moments over that band, using the cumulative bound for $j=R$. This proves the next estimate for $D_n$ by (1). Summing proves the cumulative estimate and TF gives the result by Fourier inversion.

## 2. Finite verification

At $12/19$ the [additional weights](../checks/verify_midpoint.py) give the [fourth row calculation](../checks/results/midpoint.txt) by the same method as the [other three](../checks/results/projection.txt). The [checker](../checks/verify_projection.py) uses the existing Modulation checker for the integer autocorrelations, with the same notation $C_0,U,E,V$. The parameters $(m,\log_2 S,d_{\max})$ are $(16,55,96)$ at $14/23$, $(17,56,40)$ at $9/14$, and $(17,56,96)$ at $11/17$. Take $D=(U+E)^4$ with upper fourth roots rounded up to a multiple of $10^{-14}$. In computing $V$ for $L=i_j-1$, keep the geometric-sum probabilities $e_t$ for $0\le t<2L+120$, each rounded down to a multiple of $2^{-96}$. This still gives an upper bound since the coefficients of $e_te_{t+d}$ for $d>0$ are nonpositive. As before, use
$$
                   q_j=\frac{(\sqrt V+2UE+E^2)^2}{D}
$$
with the square root rounded up. All chosen projection lengths and weights are listed in the script. Equation (1) is checked by exact rational arithmetic using $\lambda=1+1.09861\gamma$. Run with Python 3.9+ and a C++17 compiler.
