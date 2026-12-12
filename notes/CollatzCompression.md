# Uniform compression of Collatz images with the odd count retained

Write $T$ for the shortcut map, $N_j(x)$ for the number of odd inputs in its first $j$ steps, and put
$$
      \rho=\log_2 3,\quad a=1/\rho,\quad h=H_2(a),\qquad
      D_j(x)=\rho N_j(x)-j .
$$
Here $H_2$ is binary entropy in bits. For a finite interval $I$ of consecutive nonnegative integers write
$$
      \mathcal I_t(I)=\{(T^t x,N_t(x)):x\in I\}.
$$

**Stronger bounds.** The [third-moment estimate](CollatzTritCubic.md) §4 improves the exponents on $|\mathcal I_t(I)|$ to $.91982$ after $9k$ steps and $.91972015$ after $18k$, with $k=\lceil\log_2 m\rceil$. Its proof uses the general compression argument here and the [weighted version](CollatzWeightedBudget.md). We give the earlier estimates with their original inputs for comparison.

**Theorem.** Let $m=|I|\ge2$, $k=\lceil\log_2 m\rceil$. Uniformly in the location of $I$,
$$
              |\mathcal I_t(I)|\ll m^{.930434}\qquad(t\ge9k).
                                                                  \tag{1}
$$
One can use exponent $.932$ already at $t\ge4.655k$. One can also take $.93038505$ at $t\ge17.834k$. Section 3 gives further choices of time and exponent. The implied constants are ineffective.

The input is the [modulated shift bound](CollatzModulation.md), an improvement of the [two shift bounds](CollatzBarrierShifts.md) using the [one-third final block barrier estimate](CollatzStrongBarrier.md), including its Subspace Theorem step and finite checks. Compare [Weaver, rStation 28 v3](https://rstation.ai/problems/collatz/papers/28/v3) for the uniform power improvement below $h\approx.94995553$. Here we keep the number of odd inputs alongside the endpoint and give the numerical exponents explicitly. Consequences include counts of simple trajectory visits, failures of descent by a factor of two, and the terminal values tested in [finite traces, §10](CollatzFiniteTraces.md).

## 1. Input and stopping

Use $A=.930385$, $B=.429019$.
For $0\le G\le.07r$, take $S=\lfloor(r-G-20)/7\rfloor$, $P=3S$, $\ell=r+P$. In every interval of length $2^r$ there are at most
$$
          r^{O(1)}2^{A r+B G}                     \tag{2}
$$
starts having $D_j\ge-G$ throughout $0\le j\le\ell$. It already suffices to impose this bound on $D_j$ at $r,r+S,r+2S,\ell$.

The affine identity gives
$$
         T^j x=2^{D_j(x)}x+b_j(x),\qquad 0\le b_j(x)<(3/2)^j
                                                                  \tag{3}
$$
by induction. Consider an interval of length $2^R$ with integer $R\ge r$. For each start stop at the first $j\le\ell$ with $D_j<-G$. Starts that do not stop contribute at most
$$
                      r^{O(1)} 2^{R-(1-A)r+BG}                    \tag{4}
$$
individuals, by splitting the interval into $2^{R-r}$ consecutive blocks and using (2).

Group the stopped starts by $j$ and $N_j$ over the **entire** interval. The common slope is less than $2^{-G}$, and the intercept is bounded by
$$
              (3/2)^{10r/7}<2^{.84 r}<2^{R-G}.
$$
Thus by (3) each group's images lie in an interval of consecutive nonnegative integers of length $2^{\lceil R-G\rceil+2}$. Only $O(r^2)$ groups are needed, regardless of $R-r$ or the location of the interval. The regrouping without keeping a block index is important when $R>r$.

An alternative last step uses $u\le R$ shortcut steps, $b=.03461555$, and splits by $N_u$. The number with $D_u\ge-bu$ is at most
$$
     2^{R-u}\sum_{s\ge a(1-b)u}\binom us
          \le 2^{R-u(1-H_2(a(1-b)))}\le2^{R-bu}.                 \tag{5}
$$
Indeed the first $u$ parities enumerate the binary words once in each complete period of length $2^u$. After $i$ parities the endpoint depends on the remaining quotient with odd coefficient $3^{N_i}$, so the next parity distinguishes the two lifts. The binomial bound follows by tilting at $a(1-b)>1/2$. All the other starts map into at most $u+1$ intervals of length $2^{\lceil R-bu\rceil+2}$ by (3).

## 2. Iteration at a common final time

Choose a fixed target $A<z<1$ for the exponent before absorbing polynomial factors. Begin with one interval of length $2^k$ containing $I$, and set $x=1$. At every stage the current intervals have length $2^R$, $R=xk+O(1)$. Each interval carries a fixed elapsed time and a fixed number of odd inputs up to that time. Different intervals can carry different labels. We may enlarge image sets to entire intervals because each continuation depends only on the current integer and these labels.

At a stage choose constants $w,g$ satisfying
$$
       0<g\le.07w,\quad w\le x,\qquad
                        x-(1-A)w+Bg\le z .                         \tag{6}
$$
Use the first construction of §1 with $r=\min(R,\lfloor wk\rfloor)$ and $G=\lfloor gk\rfloor$, reducing $G$ to $.07r$ if necessary. This changes the scaled quantities by $O(1)$ and costs at most
$$
                          k(10w-3g)/7+O(1)
$$
steps. By (4) at most $k^{O(1)}2^{zk}$ current integers per interval do not stop. Keep each as an individual terminal node. For the others use the grouped images, adding $j$ and $N_j$ to the labels. The new intervals have rank $(x-g)k+O(1)$. Replace $x$ by $x-g$.

A fixed finite number of stages gives only $k^{O(1)}$ intervals. When $0\le x-z\le bx$, finish using (5) with $u=\min(R,\lfloor k(x-z)/b\rfloor)$, counting every resulting state individually. This leaves at most $k^{O(1)}2^{zk}$ terminal nodes overall.

At any common time $t$ at least the largest elapsed time, each individual terminal node determines a single pair by continuing from its state and adding the subsequent odd count. In particular the cardinalities of $\mathcal I_t$ are nonincreasing in $t$ by deterministic evolution of the pairs. This proves the count $k^{O(1)}2^{zk}$ at any time exceeding the sum of our stage budgets. If $z<\theta$ this is $O(m^\theta)$. Bounded $k$ can be absorbed into the constant uniformly by the trivial estimate $m$.

## 3. Choosing the stages

While $x-z>bx$, take
$$
       g=\min\{x-z,(z-Ax)/B\},\qquad
       w=(x-z+Bg)/(1-A).                                           \tag{7}
$$
Then (6) holds since $g/w\le(1-A)/(1+B)<.07$. The choice maximizes the allowed drop up to the amount still needed and uses the shortest permitted rank for this drop. Before the last such stage $w= x$ unless the process has reached its target. At each full stage the slack $z-Ax$ grows by the factor $1+A/B$. Thus every $z>A$ can be reached with a bounded number of stages depending only on $z$. In particular for any $\theta>A$ a time $O_\theta(k)$ suffices. No optimality among all compression arguments is claimed.

For the table use $z=\theta-10^{-8}$. Each row gives $|\mathcal I_t(I)|\ll m^\theta$ for $t\ge Ck$. The times $C$ strictly exceed the summed scaled costs including the optional final $(x-z)/b$, so the bounded rounding errors fit for sufficiently large $k$.

| Exponent $\theta$ | Stages (7) | Final step (5) | $C$ |
| ---: | ---: | :---: | ---: |
| .965385 | 0 | yes | 1 |
| .945193 | 1 | yes | 2 |
| .936277 | 2 | yes | 3 |
| .933125 | 3 | no | 4 |
| .932 | 3 | yes | 4.655 |
| .931661 | 3 | yes | 5 |
| .930918 | 4 | yes | 6 |
| .93061 | 5 | no | 7 |
| .9305 | 5 | yes | 7.972 |
| .930434 | 6 | yes | 9 |
| .930405 | 7 | yes | 10 |
| .9304 | 7 | yes | 10.463 |
| .930395 | 8 | no | 11 |
| .93039 | 8 | yes | 11.806 |
| .930387 | 9 | yes | 13 |
| .930386 | 10 | no | 13.842 |
| .9303855 | 10 | yes | 15 |
| .9303852 | 11 | yes | 16 |
| .93038508 | 12 | no | 17 |
| .93038505 | 12 | yes | 17.834 |

## 4. Simple trajectories and halving

For any simple shortcut orbit segment, the number of visits to **any** interval of $m$ consecutive nonnegative integers is
$$
                              O(m^{.93038505}).                       \tag{8}
$$
Indeed discard the last $\lceil17.834k\rceil$ positions of a finite segment, or discard none for an infinite simple orbit or a single turn of a periodic orbit of least period. The equal-time images of the remaining visits are distinct, so the last row applies. In particular for any simple segment and $X\ge2$,
$$
                 \sum_{\substack{x\text{ on segment}\\x\ge X}}\frac1x
                             \ll X^{-.06961495}
$$
by summing dyadic intervals. All constants here are independent of the segment.

In the same interval $I$, at most $O(m^{.93038505})$ positive integers fail to go strictly below half their starting value within $\lfloor10k/7\rfloor$ shortcut steps. More generally let $0\le\xi<.07$, $G=\xi k+1$, $S=\lfloor(k-G-20)/7\rfloor$. Apart from
$$
                       O\!\left(m^{.93038505+B\xi}\right)             \tag{9}
$$
starts there is some $j\le k+3S$ with $T^j n<2^{-\xi k}n$. For the half-value assertion take $G=2$ instead. Indeed the starts $n<2^{.84k+G}$ cost at most $O(2^{.91k})$, and for larger starts $D_j<-G$ forces the claimed descent by (3). Apply (2) to the rest, using $A<.93038505$. For halving in ordinary Collatz steps the bound also holds at $\lfloor (1+a)10k/7\rfloor$ steps, since $T^j n<n/2$ implies $\rho N_j<j-1$ by (3), and the ordinary cost is $j+N_j$.

## 5. Counting the finite trace candidates

Put $k=\lfloor\log_2 M\rfloor$, $L=\lfloor3k/2\rfloor$ as in [finite traces, §10](CollatzFiniteTraces.md). Among $M\in[2^k,2^{k+1})$ count those with
$$
             T^L n=M,\qquad T^i n\le2M\quad(0\le i\le L)
$$
for some positive integer $n$. There are
$$
                              O(2^{.930487 k})                      \tag{10}
$$
such values, even without the odd-unit restriction. The different, larger candidate set using only $k$ steps in §11 of that note is not covered by (10).

Take $r=k+2$, $G=.01339r$, $s=(1-.01339)/7$, and use only the last $\ell=r+3S$ steps, with $S$ from §1. These fit for large $k$. Write $n_j$ for their sequence of states and $D_j$ for their slope exponents from $n_0$. We have $n_j<2^r$ and $n_\ell=M\ge2^{r-2}$. By (3) every suffix of these steps has slope exponent at least $-3$ for sufficiently large $r$, since its intercept is smaller than $2^{.84r}$.

Test the single time $i=\lceil P+G\rceil$ with $P=3S$. Suppose first that $\rho N_i<P$. Then $D_i<-G$, hence $n_i<2^{r-G+1}$ by (3), and the remaining $u=\ell-i=\lfloor r-G\rfloor$ steps have slope exponent at least $G-3$. Count these intermediate states, each of which determines the terminal value. The complete-period argument from (5) in an interval of rank $\lceil r-G\rceil+1$ gives a count at most $2^{Er+O(1)}$ with
$$
                E=(1-.01339)H_2\left(a/(1-.01339)\right)<.930476 .
$$
Indeed the suffix requires at least $a(u+G-3)=ar+O(1)$ odd inputs, and the argument of $H_2$ remains strictly between $1/2$ and $1$.

Otherwise $\rho N_i\ge P$. The first block in the one-third precision argument ends at time $t_0\le i$, immediately after the $\lceil P/\rho\rceil$th odd input. From this alone the required layout follows. The next two long blocks have length at most $P$ each, and the first two cuts within the last one occur after at most $S,2S$ bits of that block. As $r\ge2P+S+G+20$ we have
$$
 i+P+S<r,\qquad i+P+2S<r+S,\qquad i+2P<r+2S .
$$
Thus the same layout and separations hold without the three intermediate barrier tests at $r,r+S,r+2S$. The first-block height proof uses only the general estimate $F\le t_0-\lceil P/\rho\rceil$ from counting zeros. The final test at $\ell$ is replaced by $D_\ell\ge-3$.

Count $n_0$ in the whole interval $[0,2^r)$, each giving only one $M$. We use the modulated shift bound from (2), derived from equation (15) of the one-third precision argument, with two adjustments. Write $\lambda_0=\log_3(119/76)$ for the exterior slope in that form.

* The terminal slope term $\lambda_0 G$ is replaced by $3\lambda_0$ since $D_\ell\ge-3$. We keep $G=.01339r$ when defining $S$. Before the next adjustment the exponent is therefore at most
$$
            Ar+(3Z/7)G+O(\log r)
                 \ \le\ Ar+.020877G+O(\log r).
$$
Here $Z=.05004447+2(.001305)-3(.001314)-.000010/12-10^{-6}$ from the four-time bound.
* The last block $C$ in that proof consists exactly of the final $S$ steps. Change its Bernoulli parameter in all three bounds from $p_0=119/195$ to $p=12/19$. Its excess $D_\ell-D_{\ell-S}$ is at least $-3$. The change in the reciprocal-weight slope term is therefore at most $3(\log_3(p/(1-p))-\lambda_0)=O(1)$ since $p>p_0$. Its cross-entropy cost above $h$ changes from the bound $.001305$ to $.000002$ per bit. This follows by evaluating $-a\log_2 p-(1-a)\log_2(1-p)-h$. Counts on $C$ were fixed in each shape, and nothing else in the reweighting changes.

The only new atom estimate is (10) of the one-third precision argument, concerning $C$ alone. Its binary fourth moment loss $\gamma_b$ can be taken as $.000165$ instead of $.000010$. To see this use §6 there at depth $m=10$. If $d(j)$ is the pair difference law on $N=2^{10}$ residues at parameter $12/19$, the odd-frequency contribution is
$$
             D_{10}'=\frac N2
                  \sum_{0\le j<N/2}(d(j)-d(j+N/2))^2
                     \le .000165\log 2 .
$$
The identity follows by Parseval after projecting onto odd frequencies. The finite inequality is checked by direct autocorrelation. Thus (15) saves
$$
       \Delta S,\qquad
       \Delta=.001305+.000010/4-.000002-.000165/4
$$
up to a bounded term, since the moment loss enters there with coefficient $P/12=S/4$. The resulting exponent per $r$ before polynomial factors is at most
$$
               A+.020877\cdot.01339-s\Delta<.930487.
$$
This proves (10).

## 6. Reproduction

Run the [integer and rational checker](../checks/verify_compression.py) with Python 3.9 or later. It uses only the standard library and assumes the certified inputs of the cited modulated shift bound. The new calculations include the suffix entropy comparison, every row in §3, and the complete binary depth-ten check in §5. For $x\ge1$ logarithms are enclosed by summing $2u^j/j$ over odd $1\le j<100$ with $u=(x-1)/(x+1)$ and adding at most $2u^{101}/(101(1-u^2))$. Decimal approximations in the program output play no role in any comparison.

## 7. A smaller set of tests at sublinear depth

Here is a variant of the finite criterion, still consisting only of explicit tests at each given ceiling. For an odd unit $M\ge7$ put
$$
 k=\lfloor\log_2 M\rfloor,\qquad J=\lfloor3k/2\rfloor,\qquad
 L=18(k+2),\qquad m_M=\min\{M,L+|\{T^L x:1\le x\le M\}|\} .
$$
The last integer is computable directly and satisfies $m_M=O(M^{.91972015})$ by the $C=18$ row of [Trit cubic](CollatzTritCubic.md) §4. Its definition uses no ineffective threshold. Retain $M$ when one of the following holds, requiring all intermediate shortcut states including the initial state to lie in $[1,2M]$.

1. $T^L(x)=M$ for some $1\le x\le2M$.
2. $T^j(u)=M$ for some $1\le u$, $u^2\le M$, $J\le j<L$.

These candidates form a subset of those in §5, by using the last $J$ steps. There are only
$$
                             O(2^{.91972015k})                      \tag{11}
$$
per octave. In fact case 1 follows by applying that same $C=18$ row to $[0,2^{k+2})$, disregarding the intermediate bounds. Case 2 costs at most $O((k+1)2^{k/2})$ by direct counting.

Use the optimal recurrence $q_t$ of [finite traces, §9](CollatzFiniteTraces.md) with the ceiling fixed at $M$. **Every positive integer reaches one if and only if** there exists a positive integer $B$ with the following properties.

* Every positive start through $B$ reaches one.
* Every retained $M>B$ satisfies $q_{2m_M}(M)=q_{m_M}(M)$.
* For every positive integer $d$ some $R>B$, $R\ge d$, satisfies $q_{m_M}(M)<1/d$ at all retained $R\le M\le3R/2$.

To see this, recall that $q_t(M)$ maximizes the convex updates on odd-unit paths of length at most $t$ ending at $M$ with all odd vertices at most $M$. The initial value on a path starting at $u$ is $1/u$. Each update replaces $v$ by $\lambda(x)v+(1-\lambda(x))3/16$ with $0<\lambda(x)<1$ at the previous odd input $x$. This finite path formula follows by induction.

If there is no positive return to $M$ on such a path, every admissible path is simple, also after inserting the intermediate even states. Any repeat would force a positive return to the terminal state by determinism. Discarding at most $L$ final odd vertices leaves vertices with distinct $T^L$ images, so every path has length at most $m_M$. Hence $q_{m_M}(M)=q_M(M)=q_{2m_M}(M)$.

If a nontrivial odd cycle exists, its odd maximum $M$ is retained in case 1, since the even states between successive odds are at most $(3M+1)/2$. Its least odd period is at most $m_M$ by injectivity of $T^L$ around the cycle. Every path in the recurrence ending there starts at an odd unit at least seven, since 1 and 5 go to 1. Thus every finite update stays strictly below $3/16$. Appending one lap to an optimum at $m_M$ strictly raises it, giving $q_{2m_M}(M)>q_{m_M}(M)$. Consequently the first two requirements exclude all nontrivial cycles.

For necessity, universal convergence gives stability as above. The comparisons then follow from the necessity in [finite traces, §§8–9](CollatzFiniteTraces.md), since $q_{m_M}(M)=q_M(M)$. Conversely, after excluding nontrivial cycles suppose some orbit is unbounded. Start at a fixed odd unit $u$ on that orbit. Every sufficiently high strict odd record $M$ on the orbit is retained. Indeed the entire preceding segment has states at most $2M$, and its shortcut length $j$ is at least $J$ for large $M$, by
$$
              M+1\le(3/2)^j(u+1),\qquad 1/\log_2(3/2)>3/2 .
$$
If $j\ge L$ use the last $L$ steps. Otherwise case 2 applies once $M\ge u^2$. The odd path to such a record has length at most $m_M$, so its convex updates give $q_{m_M}(M)\ge\min(1/u,3/16)$. For sufficiently large $d$ a first odd crossing of the supplied $R$ lands at a retained record in $[R,3R/2]$, since the previous odd value is at most $R-1$. This contradicts the last comparison. A bounded orbit is eventually periodic, completing the implication.

In fact one may require the last two tests with $B=0$ and omit the first, since the cycle test works at every ceiling $M\ge7$. The reduction gives no proof of either remaining comparison. It is a paper consequence of the path formula and image count, distinct from the full-depth Lean criterion.
