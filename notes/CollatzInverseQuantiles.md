# Multiplicities and quantiles of the inverse error

[Inverse cost](CollatzFiniteSlope.md) · [Critical probes](CollatzCriticalProbes.md) · [Forced counts](CollatzForcedCounts.md) · [Plan 033](../plans/033-inverse-errors-and-rotation-tests.md)

Use the shortcut map $T(n)=n/2$ at even inputs and $(3n+1)/2$ at odd inputs. A unit here is a positive integer coprime to three. We require **both** endpoints to be units. An inverse odd move of cost $a\ge1$ first doubles $a-1$ times and then takes the odd predecessor, thus sending $y$ to $(2^a y-1)/3$. A legal move must give a unit. At least one of the costs from one to four works from every unit by checking the six unit residue classes modulo nine, or by the [unit step](../formal/Collatz/CarryRoots.lean). Write $N_t(x)$ for the number of odd inputs up to shortcut time $t$, excluding the terminal state itself. For $T^t x=y$ and $N_t(x)=j$, write
$$
                   e=2^t y-3^j x\ge0.
$$
With $t\ge m$ count unit starts $x$ giving this $y,j$ and $e<2^m$. We first show that minimizing over unit targets gives a number $G_j(m)$ independent of $t$. The main multiplicity formula is
$$
          \lim_{j\to\infty}\frac1j\ln G_j(\lfloor cj\rfloor)
                    = h_\infty(c)-\ln3,\qquad c>\kappa,             \tag{1}
$$
where $h_\infty(c)=c\ln c-(c-1)\ln(c-1)$ and $\kappa=1.64179412\ldots$ satisfies $h_\infty(\kappa)=\ln3$. The minimum has the same exponent as the count at a typical ternary unit. The **maximum** can have a different exponent, computed below for $\log_2 3<c\le2$.

We also give finite comparisons for the single-start problem. Let $w_j$ be the worst minimum cost of $j$ inverse odd moves among units, and $r_j$ the least $m$ with $G_j(m)>0$.
The excess $r_j-w_j$ is bounded outside a set of arbitrarily small upper density, and is at most seven on a set of depths of lower density greater than $1/100$. Whether $r_j=w_j$ for every depth is open here.

## 1. Reduction and counting

Take $j\ge1$, and let $R_j$ be the units modulo $3^{j+1}$. The $j$ odd input positions $0\le i_1<\cdots<i_j<t$ give
$$
                  e=\sum_{a=1}^j 3^{j-a} 2^{i_a}.                 \tag{2}
$$
The strict cutoff forces $i_j<m$. Conversely take any list with $i_j<m$ and $e<2^m$. This list contributes exactly one start if
$$
        2^t y\equiv e\bmod 3^j,\qquad
        2^t y\not\equiv e\bmod 3^{j+1},                          \tag{3}
$$
and none otherwise. Indeed the only possible start $x=(2^t y-e)/3^j$ is then a positive integer and a unit. Its residue modulo $2^t$ is the unique one giving that parity string, by (2) and the [parity bijection](../formal/Collatz/Parity.lean). Thus all distinct lists give distinct starts. Also $e$ is coprime to three by its last term, so (3) picks exactly two members of $R_j$.

This proves the independence of $t$ claimed above, since $y\mapsto 2^t y$ permutes $R_j$. It gives the same minimum over targets restricted to exceed any threshold. The **whole distribution** over $R_j$ is independent of $t$, and the mean is
$$
        3^{-j}\#\{0\le i_1<\cdots<i_j<m: e<2^m\}
                    \le 3^{-j}\binom mj.                          \tag{4}
$$
There is a sharp factor in (4). If $m/j\to c>\alpha=\log_2 3$ with $c$ finite, the mean equals
$$
       \big(\pi(1/c)+o(1)\big)3^{-j}\binom mj,\qquad
       \pi(p)=\Pr\left\{\sum_{k\ge1}2^{-k} B_k
                             3^{B_1+\cdots+B_{k-1}}<1\right\},     \tag{5}
$$
with independent Bernoulli-$p$ variables $B_k$. In particular $0<\pi(p)<1$ for $0<p<1/\alpha$.

To prove this, draw a list uniformly among all $\binom mj$ lists. Then $e/2^m$ is the same sum truncated at $m$ with bits sampled without replacement from $j$ ones and $m-j$ zeros, in reverse time. Every fixed initial segment converges to the independent law. For $p=1/c$ and sufficiently small $\rho\in(0,1)$,
$$
    2^{-\rho}(1-p+p3^\rho)<1
$$
by the derivative at zero. This persists with a uniform strict margin at $j/m$ for large $j$. For the sample without replacement the expectation of $3^{\rho\sum_{i\le l}B_i}$ is at most $(1+(j/m)(3^\rho-1))^l$, by expanding the product and bounding the probability of ones at any $a$ fixed positions by $(j/m)^a$. Thus the expected $\rho$-th power of the tail after $k$ decays exponentially in $k$, uniformly, using subadditivity at power $\rho$. This proves convergence in law, and finiteness of the infinite sum.

Its law has no atoms. By conditioning on $B_1$, an atom of largest positive mass would have both $2z$ and $(2z-1)/3$ as atoms of the same mass if $z$ is its location. The set of largest atoms is finite, so iterated doubling forces $z=0$, contradicted by the second preimage. An initial run of two ones forces the sum above one, and a sufficiently long run of zeros gives a positive chance to stay below one. This proves (5).

## 2. The minimum and every fixed quantile

For $c>\kappa$, take $m/j\to c$. The upper bound for (1) follows from (4) by Stirling. To see the lower bound choose
$$
                \kappa<\sigma-\epsilon<\sigma+\epsilon<c'<c .
$$
Set $b=\lfloor c'j\rfloor$. First make $t-b$ inverse doublings from $y$. At the resulting unit, concatenate blocks of legal inverse words as in [Critical probes](CollatzCriticalProbes.md) §2 (5). With fixed block length $l$ each block supplies at least
$$
                 \exp\{l(h_\infty(\sigma)-\ln3-\epsilon)\}
$$
words with cost between $(\sigma-\epsilon)l$ and $(\sigma+\epsilon)l$. Use $\lfloor j/l\rfloor$ blocks and complete the remainder by legal moves of cost at most four. For all sufficiently large $j$ the total cost $S$ of these $j$ moves is below $b$. Use $b-S$ more inverse doublings at the end. The starts are all distinct by reading parity backwards.

If $s_i$ is the cost through the $i$th inverse odd move measured after the initial doublings, the error is exactly
$$
                        e=2^b\sum_{i=1}^j3^{i-1}2^{-s_i}.
$$
The sum is bounded by a constant independent of $j$ and $y$, since each full block multiplies the remaining contribution by at most $3^l2^{-l(\sigma-\epsilon)}<1$. Thus $e<2^m$. The order of the two paddings ensures the error has scale $2^b$, even at arbitrarily large $t$. Sending $\sigma\uparrow c$ and $\epsilon\downarrow0$ proves (1). In fact by (4) the proportion of unit targets exceeding the exponent by any fixed positive amount is exponentially small.

For a residue $z\in R_j$ put all errors in (2) in increasing order subject to (3) with $2^t y$ replaced by $z$, allowing all finite lists of $j$ positions. These errors are distinct since division by the precise power of two and subtraction of the first odd term recovers the positions successively. For each bound $2^m$ this is exactly the finite problem at all $t\ge m$ by taking $2^t y$ in the class $z$. Every list of errors is infinite. To see this take a unit $y$ with $2^{4j}y$ in the class $z$, choose a legal word by the four-step bound and complete it to time $4j$ by doublings. This gives one set of positions. Increasing all its positions by a common multiple of $2\cdot3^j$ preserves (3), by Euler’s theorem.

Let $\nu_j\ge1$ be integers with $\ln\nu_j/j\to\beta\ge0$, and write $e_j(z)$ for the $\nu_j$th error in that list. For the unique $c_\beta\ge\kappa$ solving $h_\infty(c_\beta)=\ln3+\beta$,
$$
        \frac1j\log_2\max_{z\in R_j} e_j(z)\longrightarrow c_\beta,
 \qquad \frac1j\log_2 e_j(z)\longrightarrow c_\beta
             \quad\text{in probability for uniform }z\in R_j.                     \tag{6}
$$
Indeed (1) gives the upper bound uniformly, while (4) and Markov's inequality exclude any lower exponent except at exponentially few units. Thus (6) holds for every fixed interior percentile of the empirical list over $R_j$.

For $\nu_j=\lceil e^{\beta j}\rceil$ one obtains a finite correction. Let $m_j$ be the least integer with $G_j(m_j)\ge\nu_j$. Write $c=c_\beta$, $v=\ln(c/(c-1))$. Then
$$
 m_j\ \ge\ cj+\frac{\ln j}{2v}
      +\frac1v\ln\left(\frac{\sqrt{2\pi(c-1)/c}}{\pi(1/c)}\right)
      +o(1),                                                       \tag{7}
$$
using $\pi$ without argument for the circle constant. Indeed $m_j/j\to c$ and (5) bounds the required multiplicity from above. Apply Stirling with leading factor $\sqrt{c/(2\pi(c-1)j)}$ and use concavity to bound $j h_\infty(m_j/j)$ by $j h_\infty(c)+v(m_j-cj)$. The same estimate without the factor $\pi(1/c)$ applies to the worst minimum total cost $w_j$ when $\beta=0$, by omitting the error cutoff in (4). For that count every parity list in $m$ positions is counted, since legality among ternary units is tested on residue classes and each list has exactly two unit lifts. Equivalently use the positive inverse words directly. Compare [Weaver, Theorem 3](https://rstation.ai/problems/collatz/papers/150/v2) for the cost correction.

## 3. Large multiplicity at exceptional targets

For $m/j\to c$ with $\alpha<c\le2$ and any $t\ge m$, the largest number of starts over all target units is
$$
                           2^{(c-\alpha+o(1))j}.                    \tag{8}
$$
For the upper bound the starts lie in an interval of length $2^m/3^j$. For $c=2$ the lower follows already from (1).

For $c<2$ choose $(2-c)/(2-\alpha)<\lambda<1$ and put $h=\lfloor\lambda j\rfloor$. Use $b=2(j-h)$ and make $t-h-b$ initial inverse doublings. Choose the unit target $y$ so the resulting integer is $-1\bmod3^{h+1}$, possible since multiplying by two permutes units. Next take $h$ inverse gaps of one. These are legal, since an input $-1\bmod3^a$ is carried to $-1\bmod3^{a-1}$ for $a\ge2$. Their raw error is $3^h-2^h$. From here (1) with $j-h$ odds at time $b$ gives at least $2^{(2-\alpha-o(1))(j-h)}$ choices with further error $e'<2^b$. The combined error satisfies
$$
             e=(3^h-2^h)2^b+3^h e'<2^{1+\alpha h+b}<2^m
$$
by the choice of $\lambda$. Taking $\lambda$ down to its lower limit proves (8). The required error cutoff and (3) are compatible with a target exceeding any prescribed size. For $\kappa<c<2$ this exponent strictly exceeds the typical one, since $h_\infty(c)/\ln2=cH_2(1/c)<c$, where $H_2$ denotes binary entropy in bits.

## 4. From the worst cost to the worst error

Put $w_0=0$. The costs $w_j$ are subadditive by concatenation, and $1\le w_{j+1}-w_j\le4$ by truncation and the four-step choice. We have $r_j\ge w_j$, since the parity string through time $m$ at $t=m$ supplies a legal inverse word of total cost at most $m$.

Here is a finite converse. From any unit target at any time $t\ge w_j$ one can realize $j$ odd moves with
$$
                  e\le 8\sum_{i=1}^j 3^{i-1}2^{w_{j-i}}.          \tag{9}
$$
Indeed, throughout the construction let $n$ be the remaining number of odds and $B$ the remaining time. Maintain feasibility, meaning there is a legal inverse word with $n$ odds of cost at most $B$. If $n>0$ and $B\ge w_{n-1}+4$, choose the next gap among the four consecutive values ending at $B-w_{n-1}$. At least one choice is legal since one can first make $B-w_{n-1}-4$ doublings and then apply the four-step choice. The remaining budget is now between $w_{n-1}$ and $w_{n-1}+3$. Otherwise use the first gap of a feasible word. The remaining budget is feasible and at most $w_{n-1}+2$. Spend the last unused steps on inverse doublings. After the $i$th gap the remaining budget is precisely the exponent of two attached to $3^{i-1}$ in (2), proving (9).

Write $d_j=w_j-\kappa j$. We get the uniform inequality
$$
              0\le r_j-w_j\le 8+\max_{0\le i\le j}d_i-d_j.         \tag{10}
$$
Indeed (9) is bounded by
$$
          2^{w_j+\max_{i\le j}d_i-d_j}
                    \frac{8}{3(2^{\kappa-\alpha}-1)}
                 < 2^{w_j+\max_{i\le j}d_i-d_j}\cdot 128 ,
$$
using $\kappa-\alpha>.056$.
Taking the ceiling of the exponent gives (10). Thus $r_j/j\to\kappa$ directly from $w_j/j\to\kappa$, and $r_j-w_j\le7$ at every record of $d_j$.

For an effective lower density of such a seven-bit bound take $\tau=3/100$ and $\ell=\alpha+\tau$. Whenever $w_j-\ell j$ is a running maximum, repeat the estimate with $\ell$ in place of $\kappa$. The geometric factor $8/(3(2^\tau-1))$ is still strictly below $128$. Each record raises the running maximum by at most $4-\ell$, so the number of these depths through $J$ is at least
$$
                     \frac{w_J-\ell J}{4-\ell}
                         >\frac{J}{100}.
$$

## 5. A density estimate for the difference

In fact for any $\epsilon>0$ some fixed $C_\epsilon$ satisfies
$$
             \#\{1\le j\le J:r_j-w_j>C_\epsilon\}
                         \le\epsilon J\qquad\text{for all }J.       \tag{11}
$$
The constants can be certified from a single finite value $w_L$. For positive integers $h,L$, call an endpoint $j$ bad if there is a length $i$ with $h\le i\le j$ and
$$
                         w_j-w_{j-i}<\ell i .
$$
At any other endpoint the terms of (9) divided by $2^{w_j}$ sum to at most
$$
           \frac{8}{3}\left(\sum_{i=1}^{h-1}(3/2)^i
                              +\sum_{i=h}^\infty 2^{-\tau i}\right)
                     < 2^{h+8},
$$
using $w_j-w_{j-i}\ge i$ for short lengths. Thus $r_j-w_j\le h+8$.

Take the rightmost bad endpoint through $J$, choose one witnessing integer interval $(j-i,j]$, and discard every bad endpoint in it. Repeat to the left until no bad endpoints remain. The intervals are disjoint and cover the bad endpoints, so their total length $S$ bounds the number of bad endpoints. Over the selected intervals the total increase in $w$ is below $\ell S$ when $S>0$. On any complementary interval of length $b$ it is at most
$$
                           w_b\le b\,w_L/L+4L
$$
by subadditivity. There are at most $S/h+1$ such intervals. If $S>0$ then $J\ge h$, so $\kappa J<w_J$ gives
$$
               \frac{S}{J}\le
                     \frac{1}{\kappa-\ell}
                         \left(\frac{w_L}{L}-\kappa+
                                                \frac{8L}{h}\right).
$$
Choose $L$ sufficiently large and then $h$ sufficiently large to prove (11).
