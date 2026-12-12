# Image compression and shorter finite trace tests from the conditional barrier

Use the notation of [Compression](CollatzCompression.md), in particular
$$
 \rho=\log_2 3,\quad a=1/\rho,\quad D_j=\rho N_j-j,\qquad
 \mathcal I_t(I)=\{(T^t n,N_t(n)):n\in I\},
$$
where $T$ is the shortcut map and $N_j$ counts odd inputs. The [conditional barrier](CollatzConditionalBarrier.md) gives the following improved bounds. Their constants are ineffective.

## 1. Schedules

For any interval $I$ of $m\ge2$ consecutive nonnegative integers and $k=\lceil\log_2 m\rceil$, each row gives
$$
                       |\mathcal I_t(I)|\ll m^\theta
                       \quad(t\ge C k).
$$

| $C$ | $\theta$ | Barrier stages |
|---:|---:|---:|
| 2 | .944329 | 1 |
| 3 | .934871 | 2 |
| 4 | .931691 | 3 |
| 5 | .93 | 3 |
| 6 | .929119 | 4 |
| 7 | .928805 | 5 |
| 8 | .92865 | 5 |
| 9 | .92857 | 6 |
| 10 | .928538 | 7 |
| 12 | .928516 | 8 |
| 15 | .928511 | 10 |
| 18 | .92851007 | 12 |

To verify these numbers use Compression §§1–3 with
$$
   A=.92851,\qquad B=.432,\qquad b=.03461555,\qquad
   S=\left\lfloor(r-G-20)/15\right\rfloor,\quad P=7S.
$$
For $0\le G\le .07r$ the count in Compression (2) up to $\ell=r+P$ holds by the conditional barrier. The intercept in Compression (3) is less than
$$
               (3/2)^{22r/15}<2^{.858r}<2^{r-G}.
$$
Thus the grouped stopping argument there is unchanged. Set $x=1$ and $z=\theta-10^{-8}$. While $x-z>bx$, set
$$
     g=\min(x-z,(z-Ax)/B),\qquad w=(x-z+Bg)/(1-A).
$$
Take $r=wk+O(1),\,G=gk+O(1)$ per Compression §2. This costs $(w+7(w-g)/15)k+O(1)$ steps and leaves rank $(x-g)k+O(1)$, so replace $x$ by $x-g$. Finish by the binary count of Compression (5), costing at most $k(x-z)/b+O(1)$. The summed costs strictly fit the stated times by the [checker](../checks/verify_conditional_compression.py). The proof for all later times follows by deterministic continuation. As in Compression §3, any $\theta>A$ is attainable in $O_\theta(k)$ steps.

## 2. Consequences

The visit count for any simple trajectory in $I$ is $O(m^{.92851007})$, by discarding at most $18k$ terminal visits and applying the last row to the distinct equal-time images of all other visits. Consequently the sum of reciprocals of visited states at least $X\ge2$ is $O(X^{-.07148993})$ by dyadic summation. For simple visits and this reciprocal sum one may also take any exponent $\theta>A$ and $1-\theta$, respectively.

At most $O(m^{.92851007})$ positive integers in $I$ fail to go strictly below half their initial value within $\lfloor 22k/15\rfloor$ shortcut steps, or within $\lfloor(1+a)22k/15\rfloor$ ordinary steps. Indeed take $r=k$, $G=2$, use the conditional barrier and proceed as in Compression §4. Starts below $2^{.858k+G}$ are negligible. For larger starts, $D_j<-G$ implies $T^j n<n/2$ and $\rho N_j<j-1$. The same reasoning with $G=\xi k+1$, for fixed $0\le\xi<.07$, gives descent below $2^{-\xi k}n$ within the same budgets outside $O_\xi(m^{.92851007+.432\xi})$ starts.

The finite criterion and candidate selection in Compression §7, with $k=\lfloor\log_2 M\rfloor$ and $L=18(k+2)$, now have
$$
                  m_M=O(M^{.92851007})
$$
and there are only $O(2^{.92851007k})$ retained candidates per octave. Both applications there use the last row of our table. The tests themselves stay the same.

## 3. The original longer candidate list

Compression (10), using only $J=\lfloor 3k/2\rfloor$ shortcut steps for every $M\in[2^k,2^{k+1})$, improves to
$$
                         O(2^{.92884k}).
$$
Indeed, for any $M$ on that list there is a trajectory ending at $M$ with all its preceding $J$ states at most $2M$. Put $r=k+2$, $G=gr$, $g=.01450031$. Keep the final $\ell=r+7S$ steps, which fit for large $k$, and denote these states $n_0,\ldots,n_\ell=M$, using $n_0$ as the origin for counts.

Use $i=\lceil P+G\rceil$. When $\rho N_i\ge P$, the initial state satisfies both tests in [conditional barrier (2)](CollatzConditionalBarrier.md) with $D=-3$. Indeed $n_0<2^r$, $n_\ell\ge2^{r-2}$ and the intercept is less than $2^{.858r}$. Counting these initial states bounds the number of their endpoints by
$$
                        r^{O(1)}2^{(.92851+.02273g)r}.
$$
Otherwise $n_i<2^{r-G+1}$ by $D_i<-G$. Count these intermediate states as in Compression §5. The remaining $\lfloor r-G\rfloor$ steps must have slope exponent at least $G-3$, hence require $ar+O(1)$ or more odd inputs. By complete binary periods the count is bounded by
$$
               2^{(1-g)H_2(a/(1-g))r+O(1)} .
$$
Both exponents are strictly below $.92884$, absorbing polynomial factors. This concerns the candidate list, and establishes no uniform comparison of the surviving finite tests.
