# Two paths forced in every interval

[Lean theorem](../formal/Collatz/ForcedTimes.lean) · [Inverse cost](CollatzFiniteSlope.md) · [After deletions](CollatzForcedCounts.md) · [Plan 032](../plans/032-forced-paths-in-every-window.md)

Let $T(2n)=n$, $T(2n+1)=3n+2$ be the shortcut and $C$ the ordinary Collatz map. Write $N_i(x)$ for the number of odd inputs to the first $i$ shortcut steps. The maps keep running through 1.

**Theorem.** In every interval $[n,n+D)$ of positive integers, for all sufficiently large $D$, there are two distinct starts $x,y$ such that for every integer $i\ge0$,
$$
\begin{aligned}
 T^i x=T^i y\ \text{or}\ T^i x=1
   &\ \Longrightarrow\
   i>41.677647\ln D,\quad N_i(x)>25.385428\ln D,\\
 C^i x=C^i y\ \text{or}\ C^i x=1
   &\ \Longrightarrow\ i>67.063075\ln D .
\end{aligned}
$$
Both implications use the *same* pair. The cutoff on $D$ is independent of $n$. Lean checks the result with the [ordinary map expanded](../formal/Audit.lean).

Consequently a balanced merger, which requires a common endpoint and a common odd count, must obey all three bounds. Even if the starts are allowed different first visits to 1, a common upper bound $r$ on the odd inputs required for those visits forces $D<\exp(r/25.385428)$ for sufficiently large $D$. No convergence of the two paths is assumed. The previous [stride argument](CollatzStrideBound.md) gave $8.63768\log_2 D$ for the shortcut time and $4.81884\log_2 D$ for the common odd count. The present lower bounds in the same units exceed $28.88874\log_2 D$ and $17.59583\log_2 D$.

## 1. A fixed cost at every unit

Call a positive integer a unit if it is coprime to three. Let $w_r$ be the [worst minimum cost](../formal/Collatz/CarryUniform.lean) of $r$ inverse odd moves over all unit targets. Each move replaces $y$ by $(2^e y-1)/3$, a unit, at a cost of $e\ge1$ shortcut steps. The [limiting result](../formal/Collatz/CarryEndpoint.lean) is
$$
                  w_r/r>\kappa,\qquad w_r/r\to\kappa,\qquad
  \kappa\ln\kappa-(\kappa-1)\ln(\kappa-1)=\ln3.
$$
Here $r>0$ and $\kappa=1.64179412\ldots$.

Fix $r$, write $s=w_r$ and set $A=2^s/3^r>1$. The [padding lemma](../formal/Collatz/ForcedBlocks.lean) says every unit $y$ has a unit preimage $x$ with *exactly* $s$ shortcut steps and $r$ odd inputs. Spend any unused steps on inverse doublings at the end of the inverse construction.

The forward formula has $2^s y=3^r x+F(x)$, where $F(x)\ge0$ depends only on $x\bmod 2^s$. Choose $B>0$ with $F(x)\le(2^s-3^r)B$ for all $x$. Then
$$
                    A(y-B)+B\le x\le Ay .
$$
The preimage is itself a unit, so $k$ repetitions give an $x$ with
$$
 T^{sk}x=y,\qquad N_{sk}(x)=rk,\qquad A^k(y-B)+B\le x\le A^k y .   \tag{1}
$$
The offset allowance $B$ stays fixed. This is the step that makes the bound uniform in the location.

## 2. A whole interval of targets

If $(B+5+H)A^k\le D$, take
$$
                         z=\lfloor n/A^k+B\rfloor+5 .
$$
Each unit $y\in[z,z+H)$ then has a preimage (1) in $[n,n+D)$. Indeed $n/A^k+B\le y<(n+D)/A^k$. The clocks $t=sk$ and $j=rk$ were chosen before $n$.

Put $g=\kappa\ln 2-\ln 3>0$. Fix $u>0$, $\beta\ge0$ with $ug+\beta<1$ and any fixed integer $M\ge0$. The [scale lemma](../formal/Collatz/ForcedScale.lean) takes
$$
      H=M+\lfloor D^\beta\rfloor,\qquad
      k=\lfloor(u/r)\ln D\rfloor+1 .
$$
Choose $r$ large enough that $(u/r)\ln A+\beta<1$. The size requirement now holds for every sufficiently large $D$, since
$$
              (B+5+H)A^k=O(D^{\beta+(u/r)\ln A}) .
$$
Thus $j>u\ln D$ and $t\ge\kappa j$. Taking $u$ up to $1/g$ at $\beta=0$ gives the three leading constants $\kappa/g$, $1/g$, $(\kappa+1)/g$. Lean verifies that $u=25.385428345$ works for the displayed decimals by rational bounds on $\kappa,\ln2,\ln3$.

## 3. Why the endpoints force the time

Take $H\ge5$ and choose two different units in the target interval. Their preimages have distinct shortcut endpoints at time $t$ and distinct ordinary endpoints at time $t+j$. Earlier equality would persist. Both endpoints are at least five, and a visit to 1 would keep the orbit in $\{1,2,4\}$. This proves the theorem, including the odd-count bound by monotonicity of $N_i$.

There is a [Lean version after arbitrary deletions](../formal/Collatz/ForcedDelete.lean). For $M=5$ the same argument works after removing any set $E$ with $3|E|\le D^\beta$. Among the target units there are at least $|E|+2$ choices separated by three, while the removed points have at most $|E|$ distinct endpoints. The [sharper paper result](CollatzForcedCounts.md) also counts preimages per target.

A completely failing window would require every unit in the target interval to fail as well. This follows from (1) and invariance of failure. The construction supplies target locations and costs. Whether those locations include a convergent start with the frequency required for [critical coverage](CollatzFormalReduction.md) is still open.
