# Two descent deadlines from factorial divisors

[Earlier schedule](CollatzSymmetricClocks.md) · [Euclidean slide](CollatzEuclideanSlide.md) · [Fast estimate](../formal/Collatz/FactorTheorem.lean) · [Longer estimate](../formal/Collatz/FactorTight.lean)

Let $C$ denote ordinary Collatz, $T$ its shortcut, $N_i$ the odd count before shortcut date $i$, and $x=1+\lfloor\log_2 X\rfloor$. For positive integers $B,X$,
$$
 \#\{1\le n\le X\mid C^j(n)>B\text{ for every }84j\le137Ux\}
 \ll X B^{-\eta}. \tag{1}
$$
The pairs $(U,\eta)=(56,0.05201)$ and $(112,0.05228)$ are both valid. The corresponding shortcut deadline is $Ux$. Section 2 gives earlier schedules down to $U=33$. These results concern descent to a growing target. At $B=1$ the estimate permits a positive density of exceptions.

## 1. Two prices for the same blocks

Use $5030m\le k<5030(m+1)$, $P=1000m$, $D=W+G$, $0\le G\le27m$, and $\rho(G)=G-\lfloor G/4\rfloor$. In any interval $[s,s+2^k)$ of nonnegative integers,
$$
 \#\{n\mid 2^i\le3^{N_i(n)}2^D \text{ for all }0\le i\le k+P\}
 \ll 2^k 2^{\rho(G)} \nu^k. \tag{2}
$$
Use the first row through $U=56$ and the second at $U=112$.

| $W$ | $c$ | $Q_0$ | $r_0$ | $\nu$ | $a$ |
|---:|---:|---:|---:|---:|---:|
| $\lfloor19m/10\rfloor$ | $49$ | $0.001035$ | $0.99863501$ | $0.964589$ | $2654$ |
| $\lfloor m/18\rfloor$ | $1.121$ | $0.0004025$ | $0.99844730$ | $0.964407$ | $93000$ |

For $m\ge10^7$, $k-\lfloor11m/5\rfloor-G\ge5000m$, so the [separation theorem](../formal/Collatz/FactorSlide.lean) applies. Both rows use the same two stopped words as [Symmetric clocks](CollatzSymmetricClocks.md) §1. In locating the words we can relax either allowance to $\lfloor11m/5\rfloor+G$. Retain the actual allowance for the first word. Its final odd count $f$ obeys $2^P\le3^f2^D$, because its length is $P$ or its count is $631m$. Its affine numerator is at most $P3^f2^D$ by applying the slope test to each summand. Use the actual $D$ also at $k,k+P$ when removing the weights.

Write $z=(1+1.709000051)/1.402309577\le1.9318132$. The [price](../formal/Collatz/TritPrice.lean) and [remaining factor](../formal/Collatz/YBudget.lean) satisfy
$$
 (2\cdot1.403^4)^D\le c^m 2^{4\rho(G)},\qquad
 c\cdot1.001^{369}\cdot1.03026^{1262}(z/2)^{2000}\le Q_0^4 .
$$
Thus up to a polynomial in $k$ the count is at most $2^{\rho(G)}z^k Q_0^m$. With $N_0=5032$ in the first row and $5031$ in the second, $Q_0\le r_0^{N_0}$, $k\le N_0m$, and $zr_0<2\nu$. The strict margin absorbs the polynomial by the [uniform transfer](../formal/Collatz/YStage.lean). The implied constant covers smaller $m$, with no claim of a useful numerical threshold.

## 2. Summing the elapsed time

Use $(U,\eta,w,V,j,N,b,F)$ from the table below and the matching row of §1. Interpret division by $w=0$ as zero. At target rank $R\ge10^7$, start from rank at most $Q=R+\lfloor2R/N\rfloor$, where rank $q$ means height at most $2^q$. For $q>R$ seek a drop by
$$
 d(q)=\lfloor q/a\rfloor+G,\qquad
 G=\lfloor(q-R)/15\rfloor+J,\qquad J=\lfloor4\lfloor R/w\rfloor/3\rfloor
$$
within $q+\lfloor100q/503\rfloor$ steps. As in [Symmetric clocks](CollatzSymmetricClocks.md) §2, $G\le q/240\le27m$ for $m=\lfloor q/5030\rfloor$. Also $W\ge\lfloor q/a\rfloor+1$. Hence a failure implies the test (2) at $k=q$ by the [affine bound](../formal/Collatz/PacedMotion.lean). Its cost is $O(2^q r^R)$, where $r=\nu\,2^{1/w}$, since $2\nu^{20}<1$.

Put $H=15(\lfloor R/a\rfloor+J-1)$. Every successful drop leaving the rank above $R$ multiplies $q-R+H$ by at most $14/15$. In particular the successive excesses $q-R$ have sum at most $15(Q-R)$, including the last attempted drop. The [time budget](../formal/Collatz/PacedContract.lean) therefore follows from
$$
 14^b(\lfloor2R/N\rfloor+H)\le15^b H,\qquad
 603(bR+15\lfloor2R/N\rfloor)\le503FR .
$$
The first inequality bounds the number of attempts by $b$. The second sums actual rank bounds over the attempts. It saves time compared with charging every attempt at $Q$.

The [local count](../formal/Collatz/PacedCount.lean) of starts through $2^{Q'}$ missing $[1,2^R]$ by $FR$, for $Q'\le Q$, is
$$
 O((R+1)^4 2^{Q'}r^R). \tag{3}
$$
Use the unchanged adaptive outer calculation of Symmetric clocks §2 with $z_0=0.9659067$. In particular $r\le z_0$, $z_0^{V+1}\le r^V$, and $j$ certifies the full outer time inequality. The fraction missing $[1,2^R]$ by $Ux$ shortcut steps is $O_{r'}((r')^R)$ for each $r'>r$. Use $R=\lfloor\log_2 B\rfloor$, $r'=2^{-\eta}$ and $84N_i\le53i$ at a first descent. This proves (1). The [early rows](../formal/Collatz/PacedFactorTable.lean) have $\eta+1/w\le0.05201$. The [fast](../formal/Collatz/PacedFactor.lean) and [long](../formal/Collatz/FactorTight.lean) certificates use the strict margins
$$
    0.964590\cdot2^{0.05201}<1,\qquad
    0.964408\cdot2^{0.05228}<1.
$$

| $U$ | $\eta$ | $w$ | $V$ | $j$ | $N$ | $b$ | $F$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 0.050690 | 758 | 76 | 27 | 55 | 11 | 14 |
| 34 | 0.050773 | 809 | 68 | 29 | 58 | 11 | 14 |
| 35 | 0.050932 | 928 | 56 | 26 | 46 | 14 | 18 |
| 36 | 0.051040 | 1031 | 50 | 26 | 45 | 15 | 19 |
| 37 | 0.051127 | 1133 | 46 | 26 | 44 | 16 | 20 |
| 38 | 0.051198 | 1232 | 43 | 25 | 41 | 17 | 22 |
| 39 | 0.051276 | 1363 | 40 | 25 | 40 | 18 | 23 |
| 40 | 0.051392 | 1619 | 37 | 24 | 38 | 20 | 25 |
| 41 | 0.051430 | 1725 | 36 | 25 | 40 | 20 | 25 |
| 42 | 0.051472 | 1859 | 34 | 26 | 41 | 20 | 25 |
| 43 | 0.051533 | 2097 | 33 | 24 | 37 | 22 | 28 |
| 44 | 0.051617 | 2545 | 31 | 23 | 35 | 24 | 30 |
| 45 | 0.051672 | 2959 | 30 | 23 | 35 | 25 | 31 |
| 46 | 0.051706 | 3290 | 30 | 24 | 37 | 25 | 31 |
| 47 | 0.051735 | 3637 | 29 | 22 | 33 | 27 | 34 |
| 48 | 0.051778 | 4311 | 28 | 22 | 33 | 28 | 35 |
| 49 | 0.051827 | 5465 | 28 | 23 | 34 | 29 | 36 |
| 50 | 0.051845 | 6061 | 27 | 24 | 35 | 29 | 36 |
| 51 | 0.051879 | 7634 | 27 | 24 | 35 | 30 | 37 |
| 52 | 0.051923 | 11495 | 26 | 21 | 31 | 33 | 41 |
| 53 | 0.051950 | 16667 | 26 | 21 | 31 | 34 | 42 |
| 54 | 0.051965 | 22223 | 26 | 22 | 33 | 34 | 42 |
| 55 | 0.051975 | 28572 | 25 | 21 | 31 | 35 | 44 |
| 56 | 0.052010 | 0 | 25 | 20 | 30 | 37 | 46 |
| 112 | 0.052280 | 0 | 22 | 21 | 36 | 85 | 103 |

## 3. First landing and terminal masses

For either row with $w=0$, every $c_0>1$, $X\ge2^R$ and finite set $A$, the fraction of starts missing $[1,2^R]$ by $Ux$ shortcut steps or first landing there in $A$ is
$$
 O_{c_0}\big(c_0^R(\nu^R+|A|2^{-R})\big). \tag{4}
$$
Here the [adaptive transfer](../formal/Collatz/PacedAdaptive.lean) uses (3) directly. The [first landing argument](../formal/Collatz/BarrierPlanHit.lean) needs the local count through $2^{Q'}$ for $R\le Q'\le Q$, time at most $128R$, and $z_0^Q\le2\nu^R$. The time bound follows from $F\le128$. The base comparison follows from $N\le2V$ and $z_0^{V+1}\le\nu^V$. For the lifted exceptional set, (3) counts any failure to enter the smaller range on time. The [prescribed-site bound](../formal/Collatz/BarrierPlanSites.lean) handles hits in $A$ during the local time. The resulting all-time estimate and the preceding avoidance bound give (4).

Compressing [persistent labels](../formal/Collatz/BarrierPlanLabels.lean) needs just one drop. At rank $q\ge10^7+1$ choose target $R=q-1$. Then $q\le Q$, so the one-stage estimate bounds the failures by $O(2^q\nu^{q-1})$. All other labels already occur one rank down or have index at most $3q$, as in the fixed-drop proof. This gives $O((2\nu)^q)$ labels. Combining with (4) by the [power sum argument](../formal/Collatz/BarrierPlanPowers.lean) gives summable $p$-th powers of both the branch masses and the component masses for $0.94772\le p<1$ using the [longer estimate](../formal/Collatz/FactorTightLanding.lean). The Hölder exponent for the collision bound becomes $5228/105228$. Bounding the total mass of failing components still requires control of their collision probability.

### 3.1. Uniform truncation of the mass distributions

Set $v=0.964407$ and $B=2v=1.928814$. At rank $R$ retain the terminal tags of states in $[1,2^R]$, or the least representatives of the components of those states. For either choice let $S_R$ be this finite list without repetitions and $a_i$ the corresponding natural densities. For each $r>v$ there is $K_r$ such that, simultaneously for all $R\ge8$,
$$
     |S_R|\le K_rB^R,\qquad \sum_{i\notin S_R}a_i\le K_r r^R .
$$
The [label and tail estimates](../formal/Collatz/FactorTightMass.lean) use the preceding one-drop bound and (4) with $c_0=r/v$. For components the exceptional landing set is empty. Every positive-mass index up to $2^R$ represents its own component and is retained. For tags the exceptional set consists of the powers of two up to $2^R$, contributing at most $(R+1)2^{-R}\le 2v^R$. This argument does not impose a height restriction after landing.

Consequently every choice of weights $0\le p_i\le a_i$ satisfies the [finite estimate](../formal/Collatz/FactorTightCompression.lean)
$$
      \sum_i p_i\le K_r r^R+
            \sqrt{K_r B^R\sum_{i\in S_R} p_i^2}.
$$
Indeed the first term bounds the sum off the list and Cauchy–Schwarz bounds the sum on it. The list is independent of the weights. The same estimate holds with the sum of squares over all indices.

The [order comparison](../formal/Collatz/FactorTightOrders.lean) gives $\sum_i a_i^p<\infty$ throughout $\log_2 B<p<1$ by taking $v<r<2^{p-1}$. It gives, for example,
$$
    \sum_i p_i\le
    \left(\sum_i a_i^{0.94772}\right)^{100000/105228}
    \left(\sum_i p_i^2\right)^{5228/105228}.
$$

## 4. Joint images on two clocks

Define $I(t,s,k)=\#\{(T^t n,N_t(n))\mid s\le n<s+2^k\}$. We have
$$
 \begin{aligned}
 I(t,s,k)&\ll1.929178^k\quad(503t\ge3821k),\\
 I(t,s,k)&\ll1.928814^k\quad(503t\ge6333k).
 \end{aligned}
$$

Use [Symmetric clocks](CollatzSymmetricClocks.md) §5 with each row of §1. We may absorb $m<20$ in the constant. A translated round takes at most $603k/503$ steps, with $G=\lfloor dk/10^6\rfloor$ and $0\le d\le2650$, so $G\le27m$. Put $c_*=377$ for the first row and $11$ for the second. The exponent on passing the test is at most $\log_2(2\nu)+3d/(4\cdot10^6)$. On failure the new rank is at most $k(1-(c_*+d)/10^6)+6$. Starting from exponent $a$ one may therefore take any $a'$ at least the passing exponent and strictly greater than $a(1-(c_*+d)/10^6)$. The strict inequality absorbs the polynomial cost of possible crossing times and odd counts.

For the [short schedule](../formal/Collatz/FactorImage.lean) take four binary rounds with exponent $0.9507066$, followed by the three translated rounds below.
$$
\begin{array}{c|rrr}
d&1388&403&0\\
a'&0.9490287&0.9482893&\log_2(1.929178)
\end{array}
$$
For the [longer schedule](../formal/Collatz/FactorTightImage.lean) take three binary rounds with exponent $0.9521013$, followed by eight translated rounds.
$$
\begin{array}{c|rrrr}
d&2571&1128&492&212\\
a'&0.9496433&0.9485617&0.9480846&0.9478741\\
\hline
d&88&33&9&0\\
a'&0.9477811&0.9477398&0.9477218&\log_2(1.928814)
\end{array}
$$
The [rational comparisons](../formal/Collatz/SlopeImage.lean) give $0.947986\le\log_2(1.929178)<0.947987$ and $0.947714\le\log_2(1.928814)<0.947715$.

A segment without repetition visits such an interval at most $O(1.928814^k)+13k$ times. All cycles together contain $O(1.928814^k)$ periodic points there. The [short trace test](../formal/Collatz/FactorTrace.lean) at $\lceil3821(k+2)/503\rceil$ has retained size and single comparison depth $O(1.929178^k)$. The [longer one](../formal/Collatz/FactorTightTrace.lean) uses $\lceil6333(k+2)/503\rceil$ steps for $k\ge1$ and $24$ for $k=0$. At the exceptional octave the direct bound by four starts suffices. Here both costs are $O(1.928814^k)$, with an exponent gain of more than $1/447$ over the binary entropy bound. The two required trace comparisons remain open.
