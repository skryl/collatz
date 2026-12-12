# A longer range of ternary cuts by reading the last inverse gaps

Take $N(A,U)$ and $M$ as in [Residual bounds](CollatzResidualBounds.md), abbreviated RB. Logarithms without subscripts are natural. Write
$$
    L=\log U,\qquad H=\min(L,L^3/A^2),\qquad
    r=\lfloor\tfrac12\log_3 U\rfloor.
$$
**Theorem.** For some absolute $c_0>0$, the bounds of RB §6 including (R1) and (R2) remain valid uniformly for
$$
              1\le A\le c_0\frac{(\log U)^{3/2}}{\sqrt{\log\log U}}.
                                                               \tag{1}
$$
The two-sided comparison RB (8) therefore holds throughout (1) whenever $A\to\infty$. In particular, the bound on the asymptotic number of exceptional pairs per count remains below $3.244\cdot10^{-10}$ using the finite verification through $2^{35}$ from [Simple correction](CollatzSimpleCorrection.md). The coefficient need not tend to zero by this argument.

The key estimate is independent of any finite verification. Call $(z,j)$ a launch at depth $A$ if $z\ge1$, $0\le j\le 2U+A$ are integers and at $Y=z+2^j$ there is a legal inverse word with first gap one, length at most $A$ and offset greater than $z$. No unit condition is imposed on its last child. For some absolute $c>0$, apart from $O(U e^{-cH})$ such launches, there is a prefix of length at most $r$ with offset greater than
$$
                         (1-e^{-cH})z.                          \tag{2}
$$
This upper bound on the exception counts the **union over all positive $z$**. It holds even for the number of exceptional word prefixes stopped at a suitable late crossing. In particular, for every fixed $D$, cuts $A\le D\log U$ have a power-saving error with an exponent depending on $D$.

## 1. Binary digits of residues

For integers $r<d\le A$ put $m=3^d$. Let $\ell$ be a positive integer with $\ell\le r/2$, and let $b$ be any integer. For $k=\ell+1,\ldots,\ell+4U$ consider
$$
              X_k=(2^k\bmod m)+bm.
$$
For every class modulo $2^\ell$ the fraction of the $X_k$ in that class is
$$
                    2^{-\ell}+O(e^{-c_1 H})                       \tag{3}
$$
for an absolute $c_1>0$. In fact $X_k\equiv m(b-\lfloor2^k/m\rfloor)\bmod2^\ell$ and $m$ is odd. Thus each class asks whether the fractional part of $2^{k-\ell}/m$ belongs to a specified half-open interval of length $2^{-\ell}$.

We use [Korobov's estimate](https://doi.org/10.1070/SM1972v018n04ABEH001870), as stated by [Fuchs, Lemma 7, equation (10), p. 483](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.369.pdf). A related application in the forward direction appears in [paper 298, C706](https://rstation.ai/problems/collatz/papers/298). For $d'\ge2$, $3\nmid h$ and $1\le N\le2\cdot3^{d'-1}$ the estimate is
$$
 \frac1N\left|\sum_{i=1}^N e^{2\pi i h2^i/3^{d'}}\right|
          \ll \exp\left(-\gamma\frac{(\log N)^3}{(d'\log3)^2}\right)
$$
with a fixed $\gamma>0$. For frequencies $1\le h\le U^{1/8}$ first cancel $3^{v_3(h)}$, giving $d'=d-v_3(h)\ge(3/8)\log_3 U$. The full periods have zero sum because the powers run through all units and $d'\ge2$. Discard a final incomplete period of length below $\sqrt U$ at cost $O(U^{-1/2})$ in the normalized sum. For a longer remainder Korobov gives $O(e^{-c_2 H})$, uniformly in these frequencies, since $d'\le A$. The Erdős–Turán inequality with cutoff $\lfloor e^{\eta H}\rfloor$ for any fixed $0<\eta<1/8$ now gives (3), absorbing a factor $1+H$ by reducing the exponent.

## 2. Stop, lift and decode

Assume $A>r$ and consider a launch with a witnessing word for which (2) fails, putting $\epsilon=e^{-cH}$. Use the sums $S_i=e_1+\cdots+e_i$ of its gaps, the multipliers $D_i=3^i2^{-S_i}$ and offsets
$$
                 b_i=\frac13\sum_{l=1}^i D_l,\qquad b_0=0.
$$
Then $b_r\le(1-\epsilon)z$ but the final offset exceeds $z$. Stop at the first $d>r$ with
$$
                     D_d>\epsilon z/d^2 .
$$
Such a $d$ exists since $\sum_{i\ge1}i^{-2}<3$, and $b_{d-1}<z$ by the same observation. In particular $D_i<3z$ for $1\le i<d$.

Form the signed integer
$$
               B_i=2^{S_i}(b_i-z),\qquad k=S_d+j.
$$
As in RB §7, legality gives $B_d\equiv2^k\bmod3^d$. Furthermore
$$
 |B_d|\le 3^d(1/3+z/D_d)\le 3^d(1/3+d^2/\epsilon).
$$
Consequently $B_d$ is one of the integers $X_k$ of §1 with $|b|\ll A^2/\epsilon$. Here $d\le k\le4U$ for large $U$, since $S_d<(\log_2 3)d+\log_2(d^2/\epsilon)$ and $j\le2U+A$. **Each** $(d,b,k)$ determines at most one stopped prefix and one launch. Indeed
$$
                  B_i-3^{i-1}=2^{e_i}B_{i-1},\qquad B_1=1-2z.
$$
Every $B_i$ is odd for $i\ge1$. For $i\ge2$ take the exact two-adic valuation to recover $e_i$, then divide to recover $B_{i-1}$. The fixed first gap gives $z$, the total gives $j$, and all recovery works for either sign of $B_d$.

## 3. A small total in the last gaps

Fix sufficiently small absolute $\delta>0$ and set $t=\lfloor\delta H\rfloor$, $\ell=1+\lfloor 1.8t\rfloor$. We take $\delta$ so small that $\ell\le r/2$ and $\ell\log 2\le c_1H/2$ for large $U$. The last $t$ gaps of our stopped word satisfy
$$
   2^{S_d-S_{d-t}}3^{-t}
       =D_{d-t}/D_d < 3d^2/\epsilon.
$$
Hence $S_d-S_{d-t}\le 1.8t$ provided
$$
               \log 3+2\log A+cH\le(1.8\log 2-\log 3)t.        \tag{4}
$$
We will ensure (4) by first taking $c$ small relative to $\delta$, then taking $c_0$ small, since $H\ge c_0^{-2}\log L$ eventually and $\log A\le(3/2)\log L$.

For fixed $d$ the event that an odd integer allows these $t$ reverse divisions with total at most $1.8t$ depends only on its residue modulo $2^\ell$. Under a uniform residue the fraction passing the test is at most
$$
          \Pr(G_1+\cdots+G_t\le1.8t)\le e^{-c_3 t}                \tag{5}
$$
where the $G_i$ are independent, with $\Pr(G_i=e)=2^{-e}$ for $e\ge1$. Indeed for a specified string of total $s\le\ell-1$ the formulas above express $B_d$ as an odd constant plus $2^s$ times an arbitrary odd integer $B_{d-t}$. This gives one class modulo $2^{s+1}$. Summing over the allowed strings proves the first inequality, and the mean is two, giving the second by the exponential moment bound.

By (3) the fraction of $k$ passing the test for any fixed $d,b$ is therefore
$$
              O(e^{-c_3t}+2^\ell e^{-c_1 H})=O(e^{-c_4 H})
$$
for an absolute $c_4>0$. There are $O(A^3/\epsilon)$ choices of $d,b$. Choose $c>0$ small enough and then $c_0>0$ small enough both for (4) and for $3\log A+2cH\le c_4 H$. By the injectivity in §2 the number of exceptions is $O(U e^{-cH})$, as claimed.

## 4. Passing to pairs

Each $(z,j)$ gives just one $(Q_j(z),T^j z)$. All but the exceptional launches are counted by the truncated test in RB §6.2 at depth $r$, with $\epsilon=e^{-cH}$. Its period $2\cdot3^{r-1}$ is $O(\sqrt U)$. The finite contributions from $z<M$, the bound $j\le v_M U+A+O_M(1)$ for $z\ge M$, and the discarded tail bound $O(1/Z)+o(1)$ after division by $U$ for $z>Z$ apply unchanged. Here $A=o(U)$ and $\epsilon\to0$. In the nonrepeating case the sharpened time estimate in RB §6.2 reads $j\le (\log_2 3)U+O(A+\log U)$ in this range. This proves the theorem. In particular the argument still bounds the sum over failing $z$ with the original coefficients in RB (R1), so any sharper independent estimate of that sum also transfers to (1).


## 5. Elementary alternative

One can omit Korobov and still treat every fixed multiple of $\log U$, or even the range
$$
      1\le A\le D\log_2\big(L/(C\log L)\big),
      \qquad D=\log_3 U,                                          \tag{6}
$$
with a sufficiently large absolute $C$. Replace $H$ by $H'=L/2^g$, where $g=\lceil A/D\rceil$. Then $H'\ge(C/2)\log L$, so §§2–4 apply unchanged with $C$ large. It suffices to prove (3) with this replacement.

For a nonnegative integer $i$ set $D_i'=D(i+2^{-i-1})$. On $D/4\le d'\le D_i'$, define
$$
      F(d',h)=\frac1{4U}\sum_{k=1}^{4U}
                         \exp(2\pi i h2^k/3^{d'}).
$$
For $3\nmid h$ we claim
$$
                |F(d',h)|\le C_*e^{-L2^{-i-3}}                   \tag{7}
$$
with an absolute $C_*$ for all $0\le i\le g$. For $i=0$ use full-period cancellation, with an error $O(U^{-1/2})$.

For the step from $i-1$ to $i$, consider $d'>D_{i-1}'$ and take
$$
   s=\lceil d'-D_{i-1}'\rceil,\qquad P=2\cdot3^{s-1},\qquad
   J=\lfloor U^{2^{-i-2}}\rfloor .
$$
We have $s\le(1-2^{-i-1})D+1$. Thus $JP/U\le 2e^{-L2^{-i-2}}$. Average the sum over translations by $aP$ with $0\le a<J$, changing the normalized sum by $O(JP/U)$. By Cauchy–Schwarz in $k$, its squared modulus is bounded, up to this error, by the average over $a,b$ of the absolute normalized correlations for translations $aP,bP$.

The diagonal costs $1/J$. For $a\ne b$, the correlation is another sum $F$ with multiplier $h(2^{aP}-2^{bP})$ after dividing out its power of three. The new depth is
$$
                 d''=d'-s-v_3(a-b).
$$
Indeed $v_3(4^n-1)=1+v_3(n)$. This gives
$$
      D/4\le D/2-1-D/8\le d''\le D_{i-1}'
$$
for large $U$. The induction hypothesis therefore yields
$$
          |F(d',h)|^2\le (C_*+O(1))e^{-L2^{-i-2}},
$$
proving (7) for $C_*$ large enough. At $i=g$ we have $D_g'\ge A$. Canceling the factors of three in the frequencies up to $U^{1/8}$ as in §1 leaves depths in $[D/4,D_g']$. Hence (7) and the same discrepancy argument prove (3) with $H'$.
