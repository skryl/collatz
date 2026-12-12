# Faster descent from a symmetric Padé estimate

[Lean theorems](../formal/Collatz/SymTheorem.lean) · [Symmetric separation](CollatzSymmetricSlide.md) · [Translated estimate](CollatzSymmetricDescent.md) · [Earlier schedule](CollatzStoppedBlocks.md)

Let $C$ denote ordinary Collatz, $T$ its shortcut and $x=1+\lfloor\log_2 X\rfloor$. For all positive integers $X,B$,
$$
 \#\{1\le n\le X\mid C^j(n)>B\ \text{whenever }84j\le7535x\}
       \ll X B^{-0.05155}. \tag{1}
$$
This uses $55x$ shortcut steps. The constant is absolute. A shorter schedule with $33x$ shortcut steps gives power $0.050531$ by $4521x/84$ ordinary steps. Section 3 gives certificates for every intermediate integer duration.

Two savings work together. The [symmetric binomial divisor](CollatzSymmetricDivisor.md) lets us find two useful blocks in a shorter prefix. Keeping the fourth root in the cost of the allowed slope deficit then pays for larger drops in rank.

## 1. A translated interval estimate

Let $N_i$ count odd inputs in the first $i$ shortcut steps. Take
$$
 6400m\le k<6400(m+1),\qquad P=1000m,\qquad
 D=\lfloor11m/5\rfloor+G,\qquad 0\le G\le27m .
$$
In every interval $[s,s+2^k)$ of nonnegative integers, the [number of starts](../formal/Collatz/SymRate.lean) satisfying
$$
        2^i\le3^{N_i}2^D\qquad(0\le i\le k+P)
$$
is
$$
        \ll 2^k 2^{\rho(G)}\nu^k,\qquad
        \rho(G)=G-\lfloor G/4\rfloor,\qquad \nu=0.964898. \tag{2}
$$
For the proof see [symmetric descent](CollatzSymmetricDescent.md) §1. The [separation argument](CollatzSymmetricSlide.md) applies for $m\ge1000$ since $k-D\ge6370.8m$. Bounded ranks are absorbed in the constant.

## 2. Converting the deficit into elapsed time

Use a row $(U,\eta,w,V,j,N,b,F)$ of the table in §3. Interpret $1/w$ and $R/w$ as zero for $w=0$. Put
$$
  r=\nu\,2^{1/w},\qquad R\ge10^7,\qquad Q=R+\lfloor2R/N\rfloor .
$$
The local goal is to reach $[1,2^R]$ from rank at most $Q$, where rank $q$ means a value at most $2^q$. From $R<q\le Q$ seek the first drop in rank by
$$
 d(q)=\lfloor q/2925\rfloor+G,\qquad
 G=\lfloor(q-R)/15\rfloor+W,\qquad
 W=\lfloor4\lfloor R/w\rfloor/3\rfloor
$$
within $q+\lfloor q/6\rfloor$ steps. For each row $N\ge30$ and either $w=0$ or $30w+320N\le wN$. These conditions imply $15(q-R)+320\lfloor R/w\rfloor\le R$, so $G\le q/240\le27m$ with $m=\lfloor q/6400\rfloor$.

A failure to drop implies the slope test through $q+P$ with $k=q$. In fact $D\ge d(q)+1$ and the [affine offset](../formal/Collatz/PacedMotion.lean) satisfies $2^iT^i n-3^{N_i}n<3^i\le 2^{i+q-d(q)-1}$ in this range. Since
$$
 \rho(G)\le\lfloor(q-R)/20\rfloor+\lfloor R/w\rfloor+1,\qquad 2\nu^{20}<1,
$$
(2) leaves $O(2^q r^R)$ possible failing states. This explains the denominator 15 in the rank drop.

For a successful drop still above target, the excess $q-R$, increased by $H=15(\lfloor R/2925\rfloor+W-1)$, [contracts](../formal/Collatz/PacedContract.lean) by a factor at most $14/15$. The two inequalities
$$
 14^b(\lfloor 2R/N\rfloor+H)\le15^b H,\qquad
 b(Q+\lfloor Q/6\rfloor)\le FR
$$
give at most $b$ drops and $FR$ steps. The [fiber count](../formal/Collatz/PacedCount.lean) from the first failed stage, summed over its rank, time and the initial octave, bounds the number of starts through $2^{Q'}$ missing the target by this time by
$$
          O\bigl((R+1)^4 2^{Q'}r^R\bigr)\qquad(Q'\le Q).
$$

For larger ranks, put $z_0=0.9659067$ and choose the largest $S\le R+\lfloor R/V\rfloor$ with $r^R\le z_0^S$. The comparisons $r\le z_0$ and $z_0^{V+1}\le r^V$ give $R\le S$ and $z_0^{S+1}\le r^R$. As in [Stopped blocks](CollatzStoppedBlocks.md) §4, take
$$
 A=(V+1)N,\qquad E=2V-N,\qquad D_0=FVN .
$$
For the [adaptive schedule](../formal/Collatz/PacedRapid.lean) the rows have $N\le2V$, $F+9\le U$, and
$$
 ((i+1)A+D_0)9^i\le UA9^i+(U-10)E10^i
$$
for every integer $i\ge0$. Indeed it suffices to check $i=j$ and $9A9^j\le(U-10)E10^j\le10A9^j$. After division by $9^i$, these comparisons place the minimum of right minus left at $j$.

The [passage estimate](CollatzUniformPassage.md) now bounds the fraction avoiding $[1,2^R]$ by $Ux$ shortcut steps by $O_{r'}((r')^R)$ for any $r'>r$. For the [ordinary clock](../formal/Collatz/PacedDeadline.lean), a first descent below the starting value satisfies $3^{N_i}\le2^i$, whence $84N_i\le53i$ and $84(i+N_i)\le137i$. Take $R=\lfloor\log_2 B\rfloor$ and $r'=2^{-\eta}$. Each row has $\eta+1/w\le0.05155$. The strict inequality $0.964899\cdot 2^{0.05155}<1$ follows by raising to power $20000$ and using
$$
 0.964899^{200}2^{10}\le0.806625,\qquad
 0.806625^{100}2^{31}<1.
$$
This proves (1) and all the variants in the table.

## 3. Earlier deadlines

The columns give shortcut coefficient $U$ and power $\eta$ for the ordinary deadline $84j\le137Ux$, followed by all schedule parameters. The [first 22 certificates](../formal/Collatz/PacedSymTable.lean) and the [last one](../formal/Collatz/PacedSym.lean) use exact arithmetic.

| $U$ | $\eta$ | $w$ | $V$ | $j$ | $N$ | $b$ | $F$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 0.050531 | 982 | 102 | 25 | 49 | 14 | 17 |
| 34 | 0.050623 | 1079 | 86 | 26 | 52 | 14 | 17 |
| 35 | 0.050712 | 1194 | 74 | 23 | 41 | 17 | 21 |
| 36 | 0.050787 | 1311 | 67 | 24 | 44 | 17 | 21 |
| 37 | 0.050862 | 1454 | 61 | 24 | 44 | 18 | 22 |
| 38 | 0.050923 | 1595 | 56 | 25 | 46 | 18 | 22 |
| 39 | 0.050998 | 1812 | 52 | 22 | 38 | 21 | 26 |
| 40 | 0.051043 | 1973 | 50 | 23 | 41 | 21 | 26 |
| 41 | 0.051104 | 2243 | 47 | 23 | 40 | 22 | 27 |
| 42 | 0.051153 | 2519 | 45 | 24 | 43 | 22 | 27 |
| 43 | 0.051203 | 2882 | 43 | 21 | 36 | 25 | 31 |
| 44 | 0.051235 | 3175 | 41 | 22 | 38 | 25 | 31 |
| 45 | 0.051281 | 3718 | 40 | 22 | 38 | 26 | 32 |
| 46 | 0.051307 | 4116 | 39 | 20 | 34 | 28 | 35 |
| 47 | 0.051359 | 5236 | 38 | 20 | 35 | 29 | 36 |
| 48 | 0.051393 | 6370 | 37 | 20 | 35 | 30 | 37 |
| 49 | 0.051415 | 7408 | 36 | 21 | 37 | 30 | 37 |
| 50 | 0.051432 | 8475 | 36 | 18 | 32 | 33 | 41 |
| 51 | 0.051469 | 12346 | 35 | 20 | 34 | 33 | 41 |
| 52 | 0.051494 | 17858 | 34 | 20 | 34 | 34 | 42 |
| 53 | 0.051511 | 25642 | 34 | 21 | 36 | 34 | 42 |
| 54 | 0.051521 | 34483 | 33 | 18 | 32 | 36 | 45 |
| 55 | 0.051550 | 0 | 33 | 19 | 33 | 37 | 46 |

## 4. First landing and terminal masses

For $X\ge2^R$, a finite set $A$ and $c_0>1$, the [fraction](../formal/Collatz/PacedSymLanding.lean) missing $[1,2^R]$ by $55x$ or first landing there in $A$ is
$$
      O_{c_0}\!\left(c_0^R(\nu^R+|A|2^{-R})\right).
$$
To control landing sites without a time restriction use the [fixed-drop version](../formal/Collatz/PacedRelay.lean), with lift $R+\lfloor R/33\rfloor$ and drops $\lfloor q/2925\rfloor$. For $R\ge10^7$, 91 such drops suffice and cost at most $128R$. Add the preceding avoidance estimate to impose the clock.

The [two distributions](../formal/Collatz/PacedSymPowers.lean) of terminal branch masses and component masses have summable $p$-th powers for $0.94845\le p<1$. This follows from the [exceptional mass outside finite lists](../formal/Collatz/PacedSymMass.lean) by the same truncation argument as in Stopped blocks, now using $0.964899\cdot2^{1-p}<1$. For either mass vector $a$ and any $0\le u_i\le a_i$, [Hölder's inequality](../formal/Collatz/PacedSymMoment.lean) gives
$$
 \sum_i u_i\le
 \left(\sum_i a_i^{18969/20000}\right)^{20000/21031}
 \left(\sum_i u_i^2\right)^{1031/21031}.
$$
A bound for the total mass of the failing components still requires information about their lower-scale fraction or their collision probability.
