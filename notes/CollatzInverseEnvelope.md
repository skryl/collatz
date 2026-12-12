# A finite envelope for inverse corrections

The [overlap lemma](../formal/Collatz/CutTailOverlap.lean) and [envelope proof](../formal/Collatz/CutTailStrong.lean) give the following bound for all nonnegative real thresholds and all depths, with the terminal child allowed to be a nonunit. We write $P_a(x)$ for the proportion of roots modulo $3^a$ that have some legal inverse word of length at most $a$ with offset greater than $x$. Then
$$
                       P_a(x)\le \frac4{(x+3/2)^2}.
$$
An [independent rational checker](../checks/verify_cut_tail_strong.py) uses only the Python standard library.

Let $x_e=(2^e x-1)/3$ and $x_{e,f}=(2^f x_e-1)/3$. For $x>1/2$ and $a\ge2$ we have
$$
 P_a(x)\le \frac29+\frac13P_{a-1}(x_2)+\frac19P_{a-2}(x_{3,2})
     +\frac13\sum_{e\ge4}P_{a-1}(x_e)
     +\frac19\sum_{f\ge4}P_{a-2}(x_{3,f}).
$$
Indeed a first gap of one or three requires a root congruent to two modulo three. Charge both classes two and eight modulo nine in full. The remaining class five has a nonunit child at gap one, so cannot succeed there because $x_1\ge0$. Its gap-three child is one modulo three, requiring an even next gap. Thus the next gap is two or at least four. All other terms use the ordinary union bound, which is available separately as $P_a(x)\le \frac13\sum_{e\ge1}P_{a-1}(x_e)$.

Take $W(u,v)=\max_i(m_iu+b_iv)$ with pairs
$$
 \begin{gathered}
 (0,200000),\ (64300,167850),\ (76500,148330),\ (79920,138412),\\
 (81060,132883),\ (81500,129363),\ (81660,127123).
 \end{gathered}
$$
The inductive bound is $P_a(x)\le C/W(x,1)^2$ where $C=(2/3)200000^2$. The last line implies the stated estimate. For $x\le 1/2$ the bound is just $2/3$, the proportion of unit roots at positive depths. For $1/2<x\le8/5$ apply the displayed overlap estimate when $a\ge2$, since at shorter depths the event is empty. For larger $x$ use the ordinary union bound. A first gap $e$ contributes at most $3C/W(2^e x-1,3)^2$. The pair of gaps $3,2$ contributes at most $9C/W(32x-7,9)^2$. With $m=81660$, the geometric remainder at gaps $e\ge6$ costs at most $C/(32mx)^2$, using $3b_6>m$. The last sum over $f\ge4$ costs at most $C/(192m^2 x_3^2)$, or $3C/(64m^2(8x-1)^2)$.

After division by $C$, select one line for each denominator and call the resulting sum $S(u,v)$ in homogeneous coordinates $x=u/v$. Thus $S$ is a positive sum of inverse squares of linear forms. The two endpoint checks $W(u,v)^2S(u,v)\le1$ suffice on an interval with these choices. Indeed normalize each endpoint vector by its positive value of $W$. On their line segment the convex functions $W$ and $S$ are each at most one. Positive scaling leaves $W^2S$ unchanged. The endpoint for infinity is $(1,0)$. The checker gives the line indices on all eleven intervals and verifies positivity and the endpoint comparisons by rational arithmetic.
