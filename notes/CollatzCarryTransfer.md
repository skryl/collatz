# Uniform inverse pressure from the carry argument

This note transfers inverse path estimates to every root. It gives an alternative proof of the positive-branch case of [Weaver, paper 127 v1, Theorem 5](https://rstation.ai/problems/collatz/papers/127/v1) and applies it to random inverse words. The dependency order is [stationary carries, §§1–4](CollatzFullEntropy.md), §§1–3 here, then the [pressure argument, §§8–9](CollatzFullEntropy.md). Section 4 below uses the resulting pressure theorem to construct one path from each root. Section 5 applies it to ordinary integers.

## 1. Positive branch rules

Fix $M\ge6$. At a unit $X\in U=\mathbb Z_3^\times$ choose each legal $1\le e\le M$ with a strictly positive probability depending only on $X\bmod3^{D+1}$, for some fixed $D\ge1$, and move to $I_e(X)=(2^eX-1)/3$. A label is legal if $2^eX\equiv4,7\bmod9$. The transition operator is Feller on the compact units, so it has a stationary probability $\mu$.

**Proposition.** There is a unique stationary law. It has a strictly positive density constant on residues modulo $3^D$, and Cesàro expectations of every continuous observable converge uniformly in the supplied root to the stationary integral.

**Proof.** Use the stationary two-sided chain $X_j$ with these labels. Use [the stationary carry argument, §§2–4](CollatzFullEntropy.md), with $q=3$, defining $P_{j,h,k}$ as the law under $\mu$ of the $k$ trits beginning at position $h$ given $X_j\bmod3^h$. Take $h\ge D$. Over $r$ steps let $S_j$ be the sum of the first $j$ exponents starting at time zero and put
$$
       F=-\sum_{j=0}^{r-1}3^j2^{-S_{j+1}},
                 \qquad X_r=2^{S_r}3^{-r}(X_0+F).
$$
For $h\ge r+D$, conditional on $X_0\bmod3^h$ the future labels through index $r-1$ reveal no further digits, since the rule needs just $D+1$ digits at each state. Conditioning on the labels and those lower digits recovers the affine permutation comparison of the carry argument. Thus (4), (5) and the monotonicity of $e_{h,k}$ there hold for $h-r\ge D$. The stationary sequence of limiting biases and the past event $E$ are defined in the same way.

The joint entropy of $r$ labels given the past through $X_0$ is at least $\xi r$ for some $\xi>0$, since at least two labels among the first six are available and there are finitely many laws, each strictly positive on the legal labels. In place of the action sequence reveal **only** $S_r$, costing at most $\log(Mr+1)$. The pair of $S_r$ and $F$ to precision $\lceil cr\rceil$, for fixed $3^c>3\cdot 2^M$ and all large $r$, determines every label. Indeed $2^{S_r} F$ is integral with absolute value below $3^r2^{Mr}$, and one recovers the exponents from the exact rational by removing the last term repeatedly. Also $F\equiv-X_0\bmod3^r$ by legality, so the first $r+D$ digits of $F$ cost at most $D\log3$ given the initial state.

Define $Q_{h,k}$ using $X_0\bmod3^{r+D}$, $S_r$ and $F\bmod3^h$ as its conditioning data, and $U_h=H(Q_{h,1})$. These are the same conditional laws as when the whole past through $X_0$ is supplied, since the labels depend on that past only through $X_0\bmod3^{r+D}$. Thus for any past event the lower bound (6) of the carry argument holds starting at $h=r+D$, with $\gamma=\xi/2$ for large $r$. At $h\ge r+D$ condition on $X_0\bmod3^h$, $S_r$, $F\bmod3^h$. These determine $X_r\bmod3^{h-r}$ and give the two conditionally independent windows of §4 there with the same fixed carry. In particular knowing the total makes the multiplier $2^{S_r}$ known, with no need to reveal the separate labels. Therefore (7) and the entire contradiction of §4 apply, showing $d_h=0$ at every $h\ge D$. This gives the claimed uniform tails.

For such laws the mass vector on unit residues modulo $3^D$ evolves by a finite transition matrix. From any state choose one of its three lifts uniformly, then choose a label by its specified probabilities and take the child residue. The remaining tail stays Haar because each branch divides by three and multiplies by a unit. The $D$th power of this matrix is strictly positive. Indeed to get from a residue $x$ to any residue $y$, first choose a legal length-$D$ word at a lift of $x$. Apply its inverse affine maps $z\mapsto(1+3z)2^{-e}$ in reverse order starting at any lift of $y$. The resulting root is congruent to $x$ modulo $3^D$ by contraction, and all intermediate states are units. The actual route projects to edges of positive matrix weight. This proves uniqueness and strict positivity of the finite stationary vector and hence uniqueness of $\mu$.

Cesàro expectations of every continuous observable converge uniformly over supplied roots to its stationary integral. Otherwise a subsequence of expected empirical measures from violating roots would converge weakly to another stationary law, by compactness and telescoping.

## 2. Finite flows and pressure

Write $Z_{M,n}(x,v)$ for the sum of $\exp(vA)$ over legal words at $x$ of length $n$, exponent sum $A$ and cap $M$. Let $P_M(v)$ be the limit of $n^{-1}\min_x\log Z_{M,n}(x,v)$, which exists by superadditivity from concatenation.

Let $\lambda(dx,e)$ be a probability on legal edges with each label density locally constant relative to Haar, and with equal initial and terminal marginals. Write $A_\lambda=\mathbb E_\lambda e$ and $S_\lambda=H_\lambda(e\mid x)$. Then
$$
                   P_M(v)\ge S_\lambda+v A_\lambda.                \tag{1}
$$
Indeed, first take positive densities on all legal edges. The conditional label probabilities define a rule as in §1 whose stationary law is the source marginal. Starting at any supplied root, the Gibbs inequality bounds $\log Z_{M,n}(x,v)$ below by the resulting path entropy plus $v$ times the expected total. The chain rule writes this as a sum of expected one-step conditional entropies and means, continuous functions of the state. Divide by $n$ and use uniform Cesàro convergence. For general $\lambda$ mix in a vanishing positive proportion of the stationary flow of the rule uniform among all legal labels. Conditional entropy is continuous on the common finite partition, which proves (1).

## 3. Direct transfer of a random word

Suppose a random word $W$ of length $n$, total $T_n$ and cap $M$ is legal from a root $\rho$ uniform on the class $2\bmod3$. Retain jointly the word and the root residue modulo $3^{n+1}$, then give the root a fresh Haar tail. Legality is unchanged, and conditional on that residue and word the endpoint is Haar on one unit class by the affine identity. Append one label at most six chosen from the endpoint modulo nine to give a child in the class two. The final law is then exactly the initial law.

The average over the $n+1$ edges is a flow $\lambda$ as required. Its densities are locally constant, since conditioning further on one more initial digit determines the extra label and leaves fresh Haar tails throughout the path. Its conditional label entropy is at least $H(W\mid\rho\bmod3^{n+1})/(n+1)$ by conditioning additionally on the time, initial root and preceding labels, then using the chain rule. Consequently
$$
 (n+1)P_M(v)\ge H(W)-n\log3-\log2+v\,\mathbb E T_n-6|v|.
$$
Apply this directly to the words of the entropy theorem at finite cap. For unrestricted exponents, fix any cap large enough for the two actions at the chosen block size $L$, and use $P_\infty(v)\ge P_M(v)$ for $v<0$. This gives the same limiting inequalities, without needing the external pressure convergence result.

## 4. A single path attaining the mean

**Corollary.** For $M=\infty$ and every real $a\ge a_*$, each unit root admits an infinite inverse path with total cost $T_n$ through $n$ odd steps satisfying $T_n/n\to a$. The same holds at finite cap $M\ge6$ for each $a_M\le a\le b_M$. In particular the optimal frequency $1/a_*$ on Haar-typical roots is attained on one path.

Use blocks of successive lengths $j=1,2,3,\ldots$. At the start of each block compare the cost already paid to $a$ times the number of steps already taken. If the difference is nonnegative, choose a legal block of minimum cost starting at the current root. Its cost is at most $a j+o(j)$ uniformly over roots by [Theorems 1–2](CollatzFullEntropy.md) and [their extension to cap six](CollatzCapEntropy.md). It is at most $4j$ in any case. If the difference is negative, at finite cap choose a maximum-cost block, whose cost is at least $aj-o(j)$ uniformly. Without a cap, instead take every exponent between $\lceil a\rceil$ and $\lceil a\rceil+3$, choosing a legal exponent at each step. Such a choice exists by the four-consecutive-exponents argument.

Every block changes the signed difference by $O_{a,M}(j)$, even at intermediate points, since costs are positive. Unless its sign changes at the block endpoints, the absolute difference grows by at most $o(j)$. A change of sign leaves absolute difference at most $O_{a,M}(j)$. Taking the last change of sign and summing the subsequent errors gives an absolute difference $o(j^2)$ after $j$ blocks, and the same order within the next block. The number of steps is asymptotic to $j^2/2$, proving the assertion.

## 5. A chain with slow first visits to one

Take the root $x_0=5$, choose the uncapped path in §4 with $a=a_*$, and denote its successive states by $x_n$. They are positive odd integers, since $(2^e x-1)/3$ is positive and odd whenever it is integral for a positive odd input. Forward iteration from each $x_n$ takes exactly $e_n=T_n-T_{n-1}$ shortcuts to the next odd integer $x_{n-1}$. None of the paths can meet one before reaching five, since the cycle of one omits five. Five then reaches one after four shortcut or five ordinary steps. Consequently the first times on the two clocks are
$$
              \tau_T(x_n)=T_n+4,\qquad \tau_C(x_n)=T_n+n+5 .
$$
They increase strictly with $n$, so the $x_n$ are distinct. Taking logarithms of the exact recursion gives
$$
 \log x_n=\log5+T_n\log2-n\log3-
                 \sum_{i=1}^n\log(1+1/(3x_i)).
$$
The last sum is $O(\log(n+1))$ by distinctness. Thus $\log x_n/n\to g_*=a_*\log2-\log3>0$ and
$$
   \frac{\tau_T(x_n)}{\log x_n}\to\frac{a_*}{g_*}=41.67764765\ldots,
   \qquad
   \frac{\tau_C(x_n)}{\log x_n}\to\frac{a_*+1}{g_*}=67.06307639\ldots .
$$
Both lower bounds hold simultaneously for the maximum finite times through **every** sufficiently large $X$, up to $o(\log X)$ additive error. Take the last term before the first $x_{n+1}>X$. Then $x_n\le X$ and $\log x_n/\log X\to1$, even though the starts need not be increasing.

This gives the lower direction for the extremal shortcut coefficient predicted by the Lagarias–Weiss stochastic models. See [Applegate and Lagarias](https://arxiv.org/abs/math/0103054) and [Leen, §9](https://doi.org/10.5281/zenodo.23268829). A matching upper bound for all finite trajectories would require a different estimate. Neither the construction nor the mean cost theorem excludes nonterminating starts.
