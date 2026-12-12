# Descent in Lean with two blocks stopped by their odd counts

[Lean endpoints](../formal/Collatz/YTheorem.lean) · [Ternary estimate](CollatzFiniteTrit.md) · [Earlier bound](CollatzTranslatedBarrier.md) · [Plan 030](../plans/030-landing-information-and-descent.md)

**Result.** Let $C$ be ordinary Collatz and $x=1+\lfloor\log_2 X\rfloor$. For all positive integers $B,X$ there is a common absolute $K$ such that
$$
 \#\{1\le n\le X\mid C^j(n)>B\text{ for all }84j\le8768x\}
 \le K X B^{-0.05084}.
$$
The same exponent holds by $64x$ steps of the shortcut map $T(2n)=n$, $T(2n+1)=3n+2$ in the dyadic avoidance estimate below. The previous Lean exponent was $0.0503155$ by $3968x/19$ ordinary steps. Here $8768/84<104.381$. The constants absorb very large finite ranges. For fixed $B$ the bound need not be smaller than $X$. In particular the proof gives no convergence conclusion at $B=1$.

The proof uses the [Padé argument](CollatzTranslatedBarrier.md) and a new way to pay for two simultaneous collisions. Stop a block when it has enough odd inputs. Its length can then vary without changing the number of high bits read from it. The bound on its odd count is deterministic. We avoid having to charge for starts with atypically many odd inputs.

Write $N_i=N_i(n)$ for the odd count through time $i$, $B_j(y)=2^j T^j y-3^{N_j(y)}y$ and $a=1709000051/10^9$. Put $P=1000m$, $H=631m$, $D=\lfloor11m/5\rfloor+G$, $0\le G\le70m$ and $12100m\le k<12100(m+1)$. The [main input](../formal/Collatz/YStage.lean) is that in every $[s,s+2^k)$, $s\ge0$, at most $O(2^k 2^G \nu^k)$ starts pass the test
$$
  2^i\le 3^{N_i}2^D\quad(0\le i\le k+P),\qquad \nu=0.965374.
$$
All constants are independent of $s,k,G$. We may take $m\ge1000$ since smaller ranks cost a fixed constant.

## 1. Selecting the two blocks

Let $L$ be the first time reaching $H$ odds from zero, capped at $P$ even if there are fewer than $H$ odds. Define $R$ by the same prescription scanning backwards through the first $k$ inputs. Then $N_L\le H$, and $L=P$ or $N_L=H$. For $L\le b\le k-R$ put
$$
 s_b=\min(N_{b+P},N_b+H),\qquad r_b=k+P-b.
$$
The sequence $s_b$ has increments zero or one. At the right endpoint $s_{k-R}=N_k$ by the definition of $R$. Each $s_b$ has a representation $N_{b+J}$ with $J\le P$, $b+J\le k$, and **either** $J=P$ **or** $s_b-N_b=H$. Indeed, if $b+P\le k$ and $N_{b+P}\le N_b+H$, use $J=P$. If $b+P\le k$ and $N_{b+P}> N_b+H$, stop at the first time reaching $H$ additional odds. When $b>k-P$, we have $R<P$ and thus $N_k-N_b\ge H$. The same stopping rule works. This choice works also at $b=k-P$ and $b=k-R$.

At the left endpoint
$$
             2^P\le 3^{s_L}\le 2^{2002m}.
$$
For the upper bound use $s_L\le 2H$ and $2^{1000}\le3^{631}\le2^{1001}$. The lower bound follows from the alternative above if the middle block contains $H$ odds. Otherwise $J=P$, so use the test at time $L+P$ and $L\ge H\ge D$. At the right endpoint $N_k\ge7570m$ by the test at $k$ and $3^{200}\le 2^{317}$, since $7570(317/200)+72.2<12100$.

The [Lean proof](../formal/Collatz/YSlide.lean) uses the sliding lemma of [Translated barrier](CollatzTranslatedBarrier.md), with $B=1002m$, $A=11000m$ and $C=6570m$. The Padé estimate applies with the parameters $(57,21,19,38,36,229,144,11)$ and scale $\min(\lfloor a_0/114\rfloor,\lfloor c_0/72\rfloor)$ for exponents $a_0\ge A,c_0\ge C$. Indeed either that scale or one less, say $l$, has $11l>B+229+12$. For exact compatibility with the symmetric sliding lemma take $U=R$, $k'=k+R-L$, and substitute $s'(i)=s_{L+\max(0,i-R)}$ using the same minimum formula everywhere. Then $k'\ge A+R$, and dates $i\in[R,k'-R]$ visit precisely $b\in[L,k-R]$ with $k'+P-i=r_b$. Consequently some such $b$ has the following property for all integers $W,V$.
$$
 |V|\le4\cdot2^{r_b-P},\quad |2^{r_b}W-3^{s_b}V|\le 2^{P-12}
          \quad\Longrightarrow\quad 2^{r_b}W=3^{s_b}V.                \tag{1}
$$

## 2. Distinct lengths and the fourth power estimate

Use [disjoint blocks](../formal/Collatz/YLayout.lean) of lengths $L,b-L,J,k-b-J,P$, with starts $0,L,b,b+J,k$. For a block of length $j$ starting at $i$, fix the accumulated odd count $s=N_{i+j}$ and let $x$ be its local input modulo $2^j$. Its high contribution is
$$
    \left\lfloor \frac{-3^{-s}B_j(x)\bmod 2^{k+P-i}}{2^{k-i}} \right\rfloor .
$$
Both powers of two use $i$ and the common terminal precision $P$, **independently of $j$**. This follows by telescoping the affine offsets and rounding after shifting by $2^i$. Thus the same five-term rounding, translated endpoint, and injectivity arguments as in the equal-length case apply. Indeed the shifted contributions sum to $n$ modulo $2^{k+P}$. Each discarded part is smaller than $2^k$, so the five high contributions sum to $2^P q+(\lfloor n/2^k\rfloor\bmod 2^P)-d$, where the reduction applies only to the head digit $\lfloor n/2^k\rfloor$, $0\le q<5$ and $0\le d<6$. There are at most two head digits in the translated interval. Record $L,J,b$, all accumulated counts, this digit and the two carries. Write $f=N_L$, $t=N_k$, $e=N_{k+P}-N_k$.

For any one block give each input $x$ of length $j$ weight $a^{N_j(x)}/(1+a)^j$. Its energy here means the summed product weight of four inputs in its recorded class whose high contributions have signed difference zero. Write $\Delta$ for the signed sum with signs $+,-,-,+$.

The first block has $B_L\le P3^f2^D$ by the slope test on its prefixes. Also $3^f2^D\ge2^P$ by the test if $L=P$, and by $f=H$ otherwise. A balanced collision of its high contributions forces $2^{k+P}W=3^fV+\Delta B_L$ with $|V|\le2\cdot2^k$. Hence $|W|\le2\cdot3^f2^{-P}+2P3^f2^{D-k-P}$. Since $\Delta B_L\equiv2^{k+P}W\bmod3^f$ and $3^f2^D\ge2^P$, this gives a [list](../formal/Collatz/BarrierSplitCollision.lean) of size $O(P3^f2^{D-P})$. The [fixed-count ternary estimate](CollatzFiniteTrit.md), normalized by $(1+a)^{4L}$ and with decay $0.34342^f$, gives first energy
$$
             \ll P 2^{D-P}1.03026^f .
$$

Split the middle block after $u$ of its $J$ inputs to maximize $2^u3^v$, where $v$ is the odd count in the suffix. The two endpoint cuts show $2^u3^v\ge\max(2^J,3^{s_b-N_b})\ge2^P$. Record $u,v$. Each summand of $B_J$ at an odd step is $2^i$ times three to the count of subsequent odds. The [maximality of the cut](../formal/Collatz/BarrierSplit.lean) therefore gives $B_J\le P2^u3^v$. A balanced collision satisfies $2^{r_b}W=3^{s_b}V+\Delta B_J$ with $|V|\le2\cdot2^{r_b-P}$. Subtract two such equations. By (1) a cell of length $2^{P-12}$ contains at most one such difference. This list has size $O(P2^u3^v2^{-P})$. Each exact difference gives a binary congruence on prefix inputs modulo $2^u$ and a ternary congruence on suffix numerators modulo $3^v$ since the prefix odd count is fixed and
$$
                 B_J=3^vB_u+2^uB_{J-u}(T^u x).
$$
More explicitly, modulo $2^u$ the full relation $3^{N_J(x)}x+B_J(x)=2^JT^Jx$ fixes $\Delta x$. Modulo $3^v$ the displayed decomposition fixes $\Delta B_{J-u}$. The map to the two local inputs is injective by parity lifting. Drop the remaining restrictions and multiply the [binary bound](CollatzTranslatedBarrier.md) by (1) of [the ternary argument](CollatzFiniteTrit.md). The two estimates together cost $O(.5005^u .34342^v)$ after normalizing by $(1+a)^{4J}$, leaving middle energy $\ll P2^{-P}1.001^u1.03026^v$.

Return to the unnormalized weight $a^{N_j(x)}$ on each block. The last block has injective high contribution on its fixed-count class, and the sum of its squared weights $a^{2e}$ is at most $a^e(1+a)^P$. The two intervening blocks cost $(1+a)^{k-L-J}$ before fourth powers. Applying the [weighted triple bound](../formal/Collatz/BarrierSplitTrip.lean) as in the equal-length proof gives, on each record of $M$ starts,
$$
    (M a^{t+e})^4\ll P^2 2^D 1.001^u1.03026^{f+v}(1+a)^{4k+2P}a^{2e}2^{-2P}.
$$
Here $f,v\le631m$ and $u+v\le1000m$. In particular
$1.001^u1.03026^{f+v}\le 1.001^{369m}1.03026^{1262m}$.

## 3. Removing the weights

Let $c=1402309577/10^9$ and $z=(1+a)/c\le1.9318132$. Since $a^{41}\ge3^{20}$ and $c^{41}\le2^{20}\le1.403^{41}$, the tests at $k$ and $k+P$ imply $c^k\le1.403^D a^t$ and $c^{k+P}\le1.403^D a^{t+e}$. Squaring and multiplying these inequalities removes the count $e$. Use $(2\cdot1.403^4)^D\le8^D\le98^m2^{4G}$. Thus
$$
 M^4\ll P^2 2^{4G} z^{4k}
  \left(98\cdot1.001^{369}1.03026^{1262}(z/2)^{2000}\right)^m .
$$
The [rational comparison](../formal/Collatz/YBudget.lean) bounds the term in parentheses by $0.001235^4$. To check the arithmetic use
$$
 [1.001(z/2)^2]^{100}\le0.0010726,\quad
 q^{100}\le351.53,\quad q^{31}\le6.156,\qquad q=1.03026^2/1.001.
$$
Now $0.001235\le0.999448^{12120}$, $k\le12120m$ and $0.999448z\le2\cdot0.9653738$. The [number of records](../formal/Collatz/YShape.lean) is at most $60(k+1)^{10}$. Enlarging $0.9653738$ to $\nu$ absorbs this polynomial and the remaining cost of the two lists.

For comparison, the [fixed-length proof](../formal/Collatz/XStage.lean) takes $k$ near $14000m$ and $L=J=P$. It caps the combined excess on any two disjoint segments of length at most $P$ at $116m$ bits. The complement is bounded with [tilts](../formal/Collatz/XTiltRate.lean) of slopes $20/43$ on the whole prefix and $7/41$ extra on the two segments. On the regular part $f+v\le1336m$. The resulting base is $0.9655$ and the ordinary power is $0.05065$ at the same deadline.

## 4. From rank to elapsed time

To reach $[1,2^R]$, take $R\ge10^7$ and begin the last part of the argument at rank at most $Q=R+\lfloor 2R/69\rfloor$. Rank $q$ means a value at most $2^q$. From rank $R<q\le Q$ ask for the first drop by
$$
 d(q)=\lfloor q/5550\rfloor+\lfloor(q-R)/20\rfloor
 \quad\text{within }q+\lfloor q/12\rfloor\text{ steps}.
$$
On failure, put $k=q$ and $G=\lfloor(q-R)/20\rfloor$. The [offset estimate](../formal/Collatz/PacedMotion.lean) $B_i<3^i$ and $D\ge1+d(q)$ imply the slope test throughout $i\le k+P$. Indeed $B_i<2^{i+k-d(q)-1}$ here. Hence there are $O(2^q2^G\nu^q)=O(2^q\nu^R)$ possible failing states, since $2\nu^{20}\le1$. The extra deficit is what lets the rank gap shrink faster far from $R$.

After each successful drop, the excess over $R$, increased by $20(\lfloor R/5550\rfloor-1)$, contracts by a factor at most $19/20$ while still above target. The [integer budget](../formal/Collatz/PacedY.lean) gives 43 drops and at most $48R$ steps. Count by the rank and time of the first obstruction using the [inverse fiber estimate](../formal/Collatz/PacedCount.lean). For every $Q'\le Q$ the number of starts through $2^{Q'}$ avoiding the target for $48R$ steps is $O((R+1)^4 2^{Q'}\nu^R)$.

To join [the adaptive part](CollatzAdaptiveDescent.md), let $z_0=0.9659067$ and choose the largest $S\le R+\lfloor R/62\rfloor$ with $\nu^R\le z_0^S$. We have $R\le S$ and $z_0^{S+1}\le\nu^R$ by $z_0^{63}\le\nu^{62}$. After $i$ adaptive drops from rank $r$ to rank $q>Q$ in time $t$, the [time inequalities](../formal/Collatz/PacedLedger.lean) are
$$
 t+10(q-S)\le iS+10(r-S),\qquad 10^i(q-S)\le9^i(r-S).
$$
There is enough time for the next $q$ steps and $48R$ more within $64r$. For the numerical comparison put $A=63\cdot69$, $E=124-69$ and $D_0=48\cdot62\cdot69$. The sufficient inequality at each $i$ is
$$
 ((i+1)A+D_0)9^i\le64A9^i+54E10^i.
$$
After division by $9^i$ the difference of the two sides is controlled by the change of sign of its increment. The certificate checks the minimum at $i=25$ and the two adjacent slopes. The [formal argument](../formal/Collatz/PacedRapid.lean) includes rounding at the two ranks.

Apply the [uniform passage estimate](CollatzUniformPassage.md) with this schedule. The fraction through $X$ missing $[1,2^R]$ by $64x$ shortcut steps is $O_r(r^R)$ for every $r>\nu$. Take $r=2^{-1271/25000}$, which exceeds $0.96537405$, and $R=\lfloor\log_2 B\rfloor$. At a first descent from above $B$ the shortcut count satisfies $3^{N_i}\le2^i$. Since $3^{53}\ge2^{84}$, we have $84N_i\le53i$ and the [ordinary time](../formal/Collatz/PacedDeadline.lean) $i+N_i$ is at most $137i/84$. This proves the result.

The [earlier deadlines](../formal/Collatz/PacedYTable.lean) add $\lfloor R/w\rfloor$ to the required drop for a chosen integer $w$. This costs at most $1/w$ in the exponent. For shortcut coefficient $U$, the table gives the power by $137Ux/84$ ordinary steps. Each column has its own constant.

| $U$ | 64 | 60 | 56 | 52 | 49 | 46 | 42 | 40 | 39 |
|---|---|---|---|---|---|---|---|---|---|
| Power | .05084 | .05079 | .05074 | .05065 | .05060 | .05050 | .05038 | .0503155 | .05025 |

## 5. First landing and the remaining gap

For $X\ge2^R$, any finite set $A$ and $c_0>1$, reject starts missing the target by $64x$ or whose first landing in $[1,2^R]$ is in $A$. The rejected fraction is
$$
 O_{c_0}\!\left(c_0^R(\nu^R+|A|2^{-R})\right).
$$
Use [a separate unrestricted estimate](../formal/Collatz/PacedYLanding.lean) for the landing sites and add the avoidance estimate. This gives [summability of the powers](../formal/Collatz/PacedYPowers.lean) of both terminal-branch and component masses for $0.94916\le p<1$. In [the moment inequalities](../formal/Collatz/PacedYMoment.lean) the exponent on the collision probability becomes $1271/26271$.

These estimates allow $A$ to be the failing sites at the lower scale. There is still no bound here making their fraction small. Even a precise count of the number of distinct landings does not force a visit to one prescribed label.

## 6. Fewer images at an earlier time

For every $s,k\ge0$ and $121t\ge998k$,
$$
 \#\{(T^t n,N_t(n))\mid s\le n<s+2^k\}\ll1.930748^k.
$$
Use [five binary rounds](../formal/Collatz/TraceImage.lean) to get exponent $0.950219$ in base two by time $5k$. Each of [three further rounds](../formal/Collatz/YImage.lean) costs at most $131k/121$ steps. At rank $k$ take $G=\lfloor dk/10^6\rfloor$ with $d=455,145,0$ successively in the estimates, from the shortest time bound to the longest.

Starts passing the slope test cost at most $O((2\nu\cdot2^{d/10^6})^k)$. At a first failure, record its date and odd count. The possible states for each such record lie in a translated interval of rank $k-D+1$ by the [affine offset bound](../formal/Collatz/StrongImage.lean). Apply the previous image estimate at that rank. If its exponent is $\alpha$, the new exponent can exceed $\alpha(1-(181+d)/10^6)$ by any positive amount to pay for the polynomial number of records, subject to covering the passing starts as well. The successive exponents are $0.949616$, $0.949307$, then $\log_2(1.930748)$ between $0.94915$ and $0.94916$.

The [trace criterion](../formal/Collatz/YTrace.lean) now uses $\lceil998(k+2)/121\rceil$ shortcut steps and $O(1.930748^k)$ retained values and comparison depth on octave $k$. This is a bound on the size of the test. Whether all its required comparisons hold remains open.
