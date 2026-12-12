# A tighter count for a common Collatz arrival time

Write $L=\log_2X$, $a=\log_2 6$, and let $\tau(n)$ denote the first visit to 1 for the ordinary Collatz map, with value $\infty$ if no visit occurs. The depth-10 certificate below sharpens the first result of [Counting Collatz starts](CollatzFastCount.md). For all sufficiently large real $X$,
$$
\begin{aligned}
 X^{0.178301915}
 &\le \max_{h\le 1.1L}\#\{X\le n<2X:\tau(n)=h\}\\
 &\le \#\{X\le n\le 3X:\tau(n)\le 1.1\log_2 n\}
 \ll X^{0.1783019193}.
\end{aligned}
$$
Here $h$ ranges over integers. The gap between the certified exponents is $4.3\cdot10^{-9}$. The proof of this estimate uses the finite inequalities and elementary steps below. The run application at the end has additional research inputs.

## The finite comparison

An admissible move from a positive odd unit $v$ uses $e\ge1$ with $2^e v\equiv4,7\bmod9$ and takes $v$ to $I_e(v)=(2^e v-1)/3$. A unit means an integer coprime to 3. Such a move has ordinary duration $e+1$. Write $Z_s(v;z)$ for the sum of $z^h$ over words of $s$ admissible moves and ordinary duration $h$, summed over all $h$.

Index five rows by $i=-2,-1,0,1,2$. Use the exact rationals
$$
 z_i=0.96354966+0.0000068i,\qquad
 r_i=\frac{3(1-z_i)}{z_i^2}\left(1-(-1)^i\,8\cdot10^{-9}\right).
$$
For each even $i$ the checker verifies a positive integer function $F$ on the units modulo $3^{10}$ satisfying
$$
 F(v)\ \ge\ z_i F(2v)+r_i z_i^2
 \mathbf1_{v\bmod9\in\{2,8\}} F((2v-1)/3)
$$
at every lift modulo $3^{11}$. The final term is evaluated only when active. For odd $i$ the checker verifies the reversed inequality. Each function is obtained by the 750th iteration of the rounded update of Section 1 of the original note, starting from $10^{17}$. The final check uses exact inequalities without rounding at $118098$ lifted residues per row. Unrolling at $v,2v,\ldots$ and iterating the resulting positive operator proves
$$
 Z_s(v;z_i)\ll r_i^{-s}\quad(i\text{ even}),\qquad
 Z_s(v;z_i)\gg r_i^{-s}\quad(i\text{ odd})
$$
uniformly in all positive odd unit roots and all $s$.

Row zero gives the upper exponent
$$
 U=1.1\log_2(1/z_0)+0.1\log_6(1/r_0)<0.1783019193.
$$
Indeed, $h-\log_2 n\ge as$ for a first arrival after $s$ odd inputs, so that $s\le0.1(L+\log_2 3)/a$. Only the last inverse odd move may end at a multiple of 3. Its unrestricted geometric sum and the sum over initial forward halvings are bounded at $z_0$. The sum over $s$ is geometric since $r_0<1$, as in Section 2 of the original note.

## Controlling the duration from every odd unit

Use these duration intervals per move, with $m_0=0.99999993$.

| Lower row $i$ | Lower endpoint $l_i$ | Upper endpoint $u_i$ |
|---:|---:|---:|
| $-1$ | $28.4245$ | $28.4344$ |
| $1$ | $28.4348$ | $28.4447$ |

For both choices of $i$ the checker verifies
$$
 \frac{r_i}{r_{i-1}}\left(\frac{z_i}{z_{i-1}}\right)^{l_i}<1,
 \qquad
 \frac{r_i}{r_{i+1}}\left(\frac{z_i}{z_{i+1}}\right)^{u_i}<1,
 \qquad
 \frac{r_0}{r_i}\left(\frac{z_0}{z_i}\right)^x>m_0
$$
where the last comparison holds at both endpoints and hence throughout the interval. The two neighboring upper rows imply that the mass $r_i^\ell z_i^h$ discarded outside this interval for $h/\ell$ is exponentially small in $\ell$. By the lower row, each sufficiently long block of $\ell$ moves thus retains mass at least $c m_0^\ell$ at the reference weights $r_0^\ell z_0^h$, uniformly in the incoming odd unit, for some absolute $c>0$.

Put $\epsilon=10^{-10}$, $\ell=\lfloor\sqrt{(1-\epsilon)L/(10a)}\rfloor$, $s=\ell^2$. Concatenate $\ell$ blocks of $\ell$ moves. Choose row $-1$ if the elapsed duration is at least $11a$ times the elapsed odd count, and row $1$ otherwise. Since $u_{-1}<11a<l_1$ and both intervals lie within $0.05$ of $11a$, each block moves the discrepancy toward zero with possible overshoot at most $0.05\ell$. The final duration satisfies $|h-11as|\le0.05\ell$.

The conditional reference masses multiply to at least $c^\ell m_0^s$. Each word weighs $r_0^s z_0^{11as+O(\ell)}$. Therefore **from every positive odd unit**, the number of distinct endpoints of these words is at least $2^{\Lambda L-O(\sqrt L)}$ where
$$
 \Lambda=(1-\epsilon)\left[1.1\log_2(1/z_0)+0.1\log_6(m_0/r_0)\right]
 >0.178301915 .
$$
Forward iteration for $s$ odd departures recovers the word uniquely. From the seed 5 the first visit to 1 occurs after $h+\tau(5)$ steps, since the cycle through 1 omits 5. Each endpoint $w$ satisfies $\log_2 w=(1-\epsilon)L+O(\sqrt L)$, by the first-arrival identity of Section 2. Multiplying $w$ by the unique power of 2 that puts it in $[X,2X)$ preserves distinctness and gives first-arrival time
$$
 \log_2 n+a(s+1)+O(\log(s+2))\le 1.1L
$$
eventually. Pigeonholing over the integer times costs $O(L)$, absorbed by the strict exponent margin. This proves the count.

## Reserves and applications

Run [`python3 checks/verify_fast_count.py`](../checks/verify_fast_count.py) to check both the original and the refined rows. The logarithmic comparisons use rational enclosures by the series in the original note. Floating point serves only to display approximations. The following are strict certified lower bounds for $\Lambda$ under two choices of the reserve and rotation cap.

| Depth | $\epsilon$ | $\kappa$ | Lower bound |
|---:|---:|---:|---:|
| 8 | $10^{-8}$ | $10^{-10}$ | $0.17830184$ |
| 8 | $10^{-10}$ | $10^{-12}$ | $0.17830185$ |
| 10 | $10^{-8}$ | $10^{-10}$ | $0.178301913$ |
| 10 | $10^{-10}$ | $10^{-12}$ | $0.178301915$ |

With the seed selection, block fusion and modular routing inputs of Section 6 of the original note, the last line gives at least $X^{0.178301915}$ disjoint runs of $\lfloor\exp(b\sqrt L)\rfloor$ integers sharing one first-arrival time at most $1.1L$, for some $b>0$. They lie in $(X,X+AX/q^{1.17}]$, where $q$ is the largest continued-fraction denominator of $\log_2 3$ at most $10^{-12}L$.

Indeed the same insertion after a first inverse move with $3\ell\le e_0\le3\ell+5$ applies. Every block lasts more than $28\ell$, so the intermediate states remain at least $2^{2\ell-2}$ and the relative loss is $O(2^{-\ell})$, as in Section 6. The fixed number $s$ and the adjustable initial forward halvings give the same clock across all choices. The reserve inequalities $30a\kappa<\epsilon$ and $7\kappa<\epsilon$ hold for both parameter pairs. Choosing $b$ small enough for the reduced cap preserves all routing requirements. The depth-10 proof changes only the word count and these parameters.
