# A verified equivalence at the critical window width

The [Lean theorem](../formal/Collatz/Coverage.lean) concerns the ordinary map $C(n)=n/2$ at even inputs and $C(n)=3n+1$ at odd inputs. Let $F$ be the positive integers whose orbits never visit 1. An anchor $n$ is missed at width $D$ when all of $n,\ldots,n+D-1$ belong to $F$. Write $m_X(D)$ for the number of such anchors from 1 through $X$, with no restriction on the right endpoint.

**Theorem.** Fix any real $A>0$, and write $D_A(X)=\lfloor\exp(A\sqrt{\log X})\rfloor$. The following statements are equivalent.

1. Every positive integer eventually visits 1.
2. For every pair of natural numbers $d,N$ there is an integer $X\ge N$ with
   $$
                         d\,m_X(D_A(X))<X .
   $$

The second condition says the missed fraction has lower limit zero. In particular we may choose a single convenient $A$. Requiring this condition with $A$ increasing as $X$ increases changes the problem. The [rotation argument](CollatzRotation.md) addresses that different range.

In the hard direction the formal proof shows the contrapositive. A single counterexample implies that for each $A>0$ there are positive integers $b,X_0$ such that $X\le b\,m_X(D_A(X))$ for all $X\ge X_0$. The constants need not be uniform in $A$. The converse follows from the absence of misses when $F$ is empty.

## 1. Why one failure yields many missed windows

The [density proof](../formal/Collatz/Density.lean) uses the implementation of AxiomMath's theorem on predecessors of a target coprime to three. A failing positive orbit contains such a target. Every one of its predecessors fails as well. Thus some positive integer $d$ satisfies
$$
              d\,\#(F\cap[1,X])\ge X
$$
for every sufficiently large $X$.

Use the shortcut $T$ that combines an odd step and its next halving. Let $N=\lfloor\lfloor\log_2 X\rfloor/q\rfloor$ for an integer $q\ge2$ chosen below and $L=\lfloor X/2^N\rfloor$. For $1\le r\le2^N$ the first $L$ starts with representative $r$ have form $r+2^N t$, $0\le t<L$. Their endpoints after $N$ shortcuts are
$$
                 T^N r+3^g t ,
$$
where $g$ counts odd inputs to $T$ in those $N$ steps. The [prefix estimate](../formal/Collatz/UniformTransfer.lean) gives one $q$ for which **every** such progression has at least $L/(4d)$ failures for all sufficiently large samples.

For this $q$, the [merger theorem](../formal/Collatz/CriticalMerger.lean) gives a positive fraction of representatives $r$ for which all $D_A(X)$ consecutive paths have the same endpoint and odd count at time $N$. These equalities survive adding $2^N t$ to every start. On each of the selected progressions every failing anchor therefore starts a fully failing block. Counting these disjoint classes and using $2^N L\ge X/2$ gives the required lower bound. The rest of this note explains the two uniform estimates.

## 2. A two-path estimate for the prefix argument

After a binary prefix, an endpoint has form $x+3^p t$ in the unrevealed digits $t$. Each new digit gives a fair next parity, since $3^p$ is odd. The probability model in Lean is simply [averaging over finite binary trees](../formal/Collatz/Fair.lean).

Order two paths by accumulated count. Write the second endpoint as $3^k$ times the first plus $c$, with $k$ the count difference. The [transition](../formal/Collatz/Pair.lean) tracks $(k,c)$, including the reversal at an odd offset and $k=0$. The origin is absorbing. Put $u=\sqrt{|c|/3^k}$. The [tail theorem](../formal/Collatz/PairTail.lean) gives
$$
             \sqrt t\,\Pr(\text{unmerged after }t)
                       \le C(1+k+u) .                              \tag{1}
$$

Here are the main ingredients. They adapt the pair process in [Leen's synchronization work](../SOURCES.md) and the [elementary pair argument](CollatzFairPairProof.md) to individual binary steps.

* For $k>0$ a move of $k$ goes up or down by one with equal probabilities. Between moves it can stay put. For $v(k)=v_2(3^k-1)$, the [valuation estimate](../formal/Collatz/Valuation.lean) bounds the time cost of a move by $v(k)+2$ in expectation, with sum at most $9H/2$ through level $H$. A [residual correction](../formal/Collatz/PairHolding.lean) converts a bound at moves into a bound per digit.
* The [visit potential](../formal/Collatz/PairVisits.lean) is nonnegative, bounded by $C+u$, and has mean drop at least one at each nonabsorbed zero gap and at least zero elsewhere. It combines $(9/10)^k u$, a concave correction in $k$ and a term accounting for [finite words that absorb bounded offsets](../formal/Collatz/PairWords.lean).
* For the time below $H$, start with the function $2\sum_{j=1}^H\min(k,j)(v(j)+2)$. Its negative second difference divided by two pays the movement cost at $k$. Its corrected version is bounded by $9Hk$. Add $Hk$ and $11H$ times the visit potential. The resulting function pays one unit per step below $H$ before absorption and at least $H^2$ at or above the boundary. Finite induction bounds $t$ times the survival probability for $t\le H^2$. Take $H=\lfloor\sqrt t\rfloor+1$.

At initial gap zero, offsets of magnitude at most $2^B$ need only $K B$ steps to reduce survival probability below any prescribed positive tolerance. In the first $100 B$ steps, the expected square-root offset contracts to a bounded value and the expected count gap is at most $10\sqrt B$. Apply (1) in the remaining time. See [PairSmall](../formal/Collatz/PairSmall.lean).

Apply this comparison at tolerance $1/(2d)$ to the progression above and each progression $s+3^g t$, $1\le s\le3^g$. The offset is bounded by $2^{2N}$. Take $q=2K+1$ so at least one full period of $2^{2KN}$ values of $t$ fits. Retain complete periods, keeping at least half the terms. Summing over $s$ compares with an initial interval of consecutive integers where the density bound applies. A merged pair cannot have different fates. This proves the prefix estimate with the stated factor $4d$.

## 3. From pairs to a whole window

A block is represented by a [finite set of points](../formal/Collatz/Block.lean) $(p,x)$ encoding the endpoints $x+3^p t$. Equal points stay equal, so duplicates can be deleted. At a fresh bit $b$, put $y=x+3^p b$, $e=y\bmod 2$. The point becomes $(p+e,T(y))$. The number $K$ of points never increases.

For a center $z$ use the total deviation $V_z=\sum\sqrt{|x-3^p z|}$ and update the center to $(z+b)/2$. The signed deviations update by $E\mapsto(3^e E+e)/2$. The [expected total deviation](../formal/Collatz/BlockMass.lean) at the next step is at most $(31/32)V_z+K$. The weight of a family is its largest count minus its smallest, plus $\inf_z V_z$.

**Initial reduction.** Assume $D\le2^{m^2}$, $m\ge1$. At depth $t$ let $h=D3^p/2^t$. Mark a point good when $h\ge1$ and $|x-3^p z|\le(t+1)h$. All initial points are good at $z=0$. If a good point gives a child that fails this test, the child's deviation in absolute value is at most $t+2$. Its count and endpoint modulo $2t+5$ identify it uniquely among these children. This bounds the number of new exceptions by $(t+2)(2t+5)$. Meanwhile the sum of $\sqrt h$ contracts by a factor at most $31/32$ in expectation. At time $64m^2$ the [expected number of remaining points](../formal/Collatz/BlockCompression.lean) is $O(m^6)$.

**Iterating the pair estimate.** Remove a point of maximum count and compare its image with the image of a point of maximum count among the rest. Restoring it increases the number of images by at most the indicator that this pair has not merged. The count differences telescope, and each point's deviation is used at most twice. Thus after $n>0$ more bits the [expected excess over one](../formal/Collatz/BlockPairs.lean) is at most
$$
                    C(R+K+2 V_z)/\sqrt n ,
$$
where $R$ is the count range. The analogous [bound on the expected range](../formal/Collatz/BlockSpread.lean) has no factor $1/\sqrt n$. It follows from the same removal argument and the visit potential.

At depth $t\ge m^2$, allow $64t$ new bits for contraction of deviations, then $63t$ for the pair comparison. The expected size at $128t$ is at most $1+C(t+\mathbb E K_t)/\sqrt t$. Four such stages reduce $O(m^6)$ to $O(m^2)$. After one more contraction and $n$ further bits the [stage bounds](../formal/Collatz/BlockStages.lean) give expected size at most $1+C m^2/\sqrt n$ and expected weight at most $C m^2$.

**Positive merger probability.** A pair with count gap $O(\sqrt n)$ and square-root offset at most $n^4$ has a [uniformly positive chance](../formal/Collatz/PairPositive.lean) to merge within $n$ steps. Divide the descent into a fixed number of stages. At each stage stop on hitting a lower or upper level. The gap is a fair walk between these boundaries. The valuation bound on translated intervals controls the time to exit. With enough stages each downward exit within its allotted time has probability at least $1/3$. At level zero use the equal-count estimate, allowing an error for large offsets controlled by the offset moment.

When $m^2=O(\sqrt n)$ the first stages leave bounded expected size and expected weight $O(\sqrt n)$. A selected pair can now reduce the size with positive probability. An [induction on the size bound](../formal/Collatz/BlockPositive.lean) accounts for the change in weight at each reduction and gives positive probability of merging the whole family. The [schedule proof](../formal/Collatz/CriticalSchedule.lean) fits every stage into the specified prefix length. The [lifting identity](../formal/Collatz/BlockLifting.lean) turns the resulting probability into the fraction of positive representatives. This proves the merger theorem for each fixed coefficient.

## 4. Scope of the verification

The [audit](../formal/Audit.lean) expands both sides of the equivalence using the ordinary map and explicit integer quantifiers. It also checks transitive axiom dependencies, including the imported density implementation. The [finite checks](../checks/verify_fair.py) independently compare the pair and family calculations with enumeration. [Reproduction guide](../formal/README.md)

This theorem leaves the fixed-coefficient missed fraction unresolved. It requires no Brownian approximation, limit law for colors, or unverified preprint as an extra mathematical hypothesis.
