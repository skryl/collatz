# Descent from six ternary digits

[Fourth moment](CollatzFiniteTrit.md) · [Rate proof](../formal/Collatz/SixRate.lean) · [Clocks](../formal/Collatz/SixClock.lean) · [Earlier deadlines](../formal/Collatz/SixRows.lean)

Write $x=1+\lfloor\log_2 X\rfloor$, let $C$ be ordinary Collatz, and let $T$ be its shortcut. For every row in the table below, all positive integers $B,X$ satisfy
$$
 \#\{1\le n\le X\mid C^j(n)>B\text{ for all }84j\le 137Ux\}
 \ll X B^{-\eta}.                                                     \tag{1}
$$
The corresponding shortcut deadline is $Ux$. In particular the exponent is $0.05331$ by $119x$ shortcut steps, and $0.05304$ by $60x$ shortcut steps. At the previous [factorial deadlines](CollatzFactorialClocks.md) $56x$ and $112x$ the exponents increase from $0.05201$ and $0.05228$ to $0.05297$ and $0.053306$. As before, the inequality gives no nontrivial bound at $B=1$.

## 1. The smaller remaining factor

Keep the parameters of [Factorial clocks](CollatzFactorialClocks.md) §1. Thus $5030m\le k<5030(m+1)$, $P=1000m$, $D=W+G$, $0\le G\le 27m$, and $\rho(G)=G-\lfloor G/4\rfloor$. In every interval of $2^k$ nonnegative integers, the number of starts satisfying
$$
   2^i\le3^{N_i(n)}2^D\qquad (0\le i\le k+P)
$$
is $O(2^k 2^{\rho(G)}\nu^k)$ with the following data. Here $N_i$ counts the odd inputs through the first $i$ shortcut steps.

| Row | $W$ | $c$ | $Q_0$ | $r_0$ | $\nu$ | $a$ |
|---|---:|---:|---:|---:|---:|---:|
| Fast | $\lfloor19m/10\rfloor$ | $49$ | 0.000028977 | 0.99792524 | 0.9639028 | 2654 |
| Tight | $\lfloor m/18\rfloor$ | $1.121$ | 0.0000112695 | 0.99773793 | 0.9637219 | 93000 |

Indeed, the [stopped blocks](CollatzStoppedBlocks.md) have $f,v\le631m$ and $u+v\le1000m$. Each ternary digit costs at most $3\lambda=1.01865$ by the new [six-digit estimate](CollatzFiniteTrit.md). With $z=(1+1.709000051)/1.402309577\le1.9318132$, set $q=1.01865^2/1.001$. The [rational comparison](../formal/Collatz/YBudget.lean) uses
$$
 [1.001(z/2)^2]^{100}\le0.0010726,\qquad
 q^{100}\le36.441,\qquad q^{31}\le3.048548.
$$
The fourth power in the translated count therefore has remaining factor per $m$
$$
 c\,1.001^{369}\,1.01865^{1262}(z/2)^{2000}
 \le c\,(0.0010726)^{10}(36.441)^6\,3.048548\le Q_0^4.
$$
For $m\ge10^7$ the same separation applies and $k\le5031m$. In both rows $Q_0\le r_0^{5031}$ and $zr_0<2\nu$. As in the preceding argument the strict margin absorbs all polynomial factors. The smaller ranks require only an adjustment of the implied constant.

## 2. Using more of the available slope allowance

Use the fast row at $U\le60$ and the tight row at $U>60$. A zero in the $w$ column means the corresponding term $1/w$ is taken as zero.

| $U$ | $\eta$ | $w$ | $V$ | $j$ | $N$ | $b$ | $F$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | .051131 | 524 | 45 | 28 | 46 | 10 | 13 |
| 35 | .051508 | 653 | 34 | 27 | 38 | 13 | 17 |
| 38 | .051829 | 826 | 28 | 28 | 37 | 15 | 19 |
| 40 | .052128 | 1097 | 24 | 25 | 31 | 19 | 24 |
| 44 | .052403 | 1571 | 21 | 24 | 28 | 23 | 29 |
| 48 | .052670 | 2707 | 19 | 23 | 26 | 28 | 35 |
| 50 | .052744 | 3384 | 18 | 22 | 25 | 30 | 38 |
| 53 | .052828 | 4721 | 17 | 23 | 25 | 32 | 40 |
| 56 | .052970 | 14300 | 17 | 21 | 24 | 37 | 46 |
| 60 | .053040 | 0 | 16 | 20 | 23 | 41 | 51 |
| 64 | .053100 | 4777 | 16 | 22 | 25 | 43 | 53 |
| 72 | .053181 | 7758 | 15 | 22 | 24 | 50 | 62 |
| 88 | .053268 | 24284 | 15 | 22 | 25 | 64 | 79 |
| 112 | .053306 | 250000 | 15 | 22 | 26 | 84 | 103 |
| 119 | .053310 | 0 | 15 | 21 | 26 | 90 | 110 |

Take target rank $R\ge10^7$ and start at rank at most $Q=R+\lfloor2R/N\rfloor$. At each $R<k\le Q$ ask for a drop by $\lfloor k/a\rfloor+G$, with
$$
 G=\lfloor(k-R)/15\rfloor+J,\qquad J=\lfloor4\lfloor R/w\rfloor/3\rfloor.
$$
The new [rank bound](../formal/Collatz/PacedMotion.lean) permits $N\ge23$. For nonzero $w$ each row has $w\ge500$ and $344w+3740N\le15wN$. Hence
$$
 172(k-R)+3740\lfloor R/w\rfloor \le 15 R,
 \qquad G\le k/187\le27\lfloor k/5030\rfloor.
$$
The first inequality also holds at $w=0$ since $344\le15N$. The last follows for $k\ge10^7$ from $187\cdot27=5049>5030$. This wider allowance is available for these specific factorial blocks. The previous schedules retain their original sufficient conditions.

All other steps follow [Factorial clocks](CollatzFactorialClocks.md) §2. In particular put $H=15(\lfloor R/a\rfloor+J-1)$, $r=\nu 2^{1/w}$ and $z_0=0.9659067$. The rows satisfy
$$
 14^b(\lfloor2R/N\rfloor+H)\le15^bH,\quad
 603(bR+15\lfloor2R/N\rfloor)\le503FR,\quad
 r\le z_0,\quad z_0^{V+1}\le r^V.
$$
The [outer calculation](../formal/Collatz/PacedRapid.lean) uses $A=(V+1)N$ and $E=2V-N$ with
$$
 9A\,9^j\le (U-10)E\,10^j\le10A\,9^j,
 \qquad ((j+1)A+FVN)9^j\le UA\,9^j+(U-10)E\,10^j.
$$
This gives a fraction $O_{r'}((r')^R)$ avoiding $[1,2^R]$ by $Ux$ shortcut steps for every $r'>r$. In the fast rows $\eta+1/w\le0.05304$ and $0.963903\cdot2^{0.05304}<1$. In the tight rows $\eta+1/w\le0.05331$ and $0.963722\cdot2^{0.05331}<1$. Taking $R=\lfloor\log_2B\rfloor$ and $r'=2^{-\eta}$ proves (1), since $84 N_i\le53i$ at the first descent.

## 3. Landing and masses

The [longer schedule](../formal/Collatz/SixLanding.lean) gives first-landing estimates as in [Factorial clocks](CollatzFactorialClocks.md) §3 with $\nu=0.9637219$. For $c_0>1$, $X\ge2^R$ and any finite $A$, the fraction missing $[1,2^R]$ by $119x$ shortcut steps or landing first in $A$ is
$$
 O_{c_0}\!\left(c_0^R(\nu^R+|A|2^{-R})\right).
$$
The series of $p$-th powers of branch masses and component masses converge for $0.94669\le p<1$. The corresponding Hölder exponent in the paired collision estimate is $5331/105331$. The [number of distinct persistent labels](../formal/Collatz/SixMass.lean) through $2^R$ is $O(1.9274438^R)$. The omitted terminal or component mass is $O_r(r^R)$ for any $r>0.9637219$. These statements leave the mass of failing components unresolved.
