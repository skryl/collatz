# When do the two inverse branches of Collatz first differ?

**Both questions in [Sébastien Palcoux's 2017 problem](https://mathoverflow.net/questions/288807) have affirmative answers.** The first unequal counts always differ by exactly one. The proposed record list is complete, apart from the vacuous record at the first integer. The proof assumes nothing about convergence.

Use the shortcut $C(x)=x/2$ for even $x$ and $C(x)=(3x+1)/2$ for odd $x$. Each shortcut takes either the first or both arrows of the ordinary triple. Write

$$
P_j(x)=\#\{z:C^j(z)=x\},\qquad b(x)=(2x-1)/3\quad(x\equiv2\bmod 3).
$$

For a fork $n\equiv2\bmod 3$, set $A=2n$, $B=b(n)$ and let $k$ be the first positive level where $P_k(A)\ne P_k(B)$. Then

$$
\boxed{
\bigl(k,P_k(A)-P_k(B)\bigr)=
\begin{cases}
(1,-1), & n\equiv8\pmod9,\\
(1+v_3(4n+1),1), & n\equiv2,5\pmod9 .
\end{cases}
}
$$

Here $v_3(m)$ is the exponent of 3 in $m$. The levels count distinct labels at **exactly** the indicated depth. A label may reappear at another depth.

| $n$ | $A$ | $B$ | Counts at $A$ from level 1 through $k$ | Counts at $B$ from level 1 through $k$ |
| ---: | ---: | ---: | --- | --- |
| 2 | 4 | 1 | 1, 2, **3** | 1, 2, **2** |
| 5 | 10 | 3 | 1, **2** | 1, **1** |
| 8 | 16 | 5 | **1** | **2** |
| 20 | 40 | 13 | 1, 2, 3, 5, **7** | 1, 2, 3, 5, **6** |
| 182 | 364 | 121 | 1, 2, 3, 5, 7, 10, **13** | 1, 2, 3, 5, 7, 10, **12** |

## Proof of the first difference

The two possible predecessors are distinct and their preimages at each fixed depth are disjoint because $C$ is a function. Thus $P_0=1$ and

$$
P_{j+1}(x)=P_j(2x)+
\begin{cases}
P_j(b(x)), & x\equiv2\pmod3,\\
0, & \text{otherwise}.
\end{cases}
$$

In particular **$P_j$ has period $3^j$**. Induct on $j$. Adding $3^{j+1}$ to $x$ preserves the choice of branches and changes their arguments by $2\cdot3^{j+1}$ and $2\cdot3^j$ respectively.

**Lemma.** If $x+1=3^h u$ with $3\nmid u$ and $y+1=3(x+1)$, then

$$P_i(y)=P_i(x)\quad(0\le i\le h),\qquad P_{h+1}(y)=P_{h+1}(x)+1.$$

The equalities follow from periodicity since $y-x=2\cdot3^h u$. For the last assertion use induction on $h$. When $h=0$, only $y$ has two predecessors. When $h>0$, both have two. At level $h+1$ the contributions from $2x$ and $2y$ are equal by periodicity. The remaining pair satisfies

$$b(x)+1=3^{h-1}(2u),\qquad b(y)+1=3(b(x)+1).$$

Apply the induction hypothesis. This is the only term that contributes to the difference. It makes precise the repeated odd predecessor pattern suggested in [Collag3n's answer](https://mathoverflow.net/a/289157).

**Apply the lemma.** Since $A\equiv1\bmod3$, it has just one predecessor. The vertex $B$ has two precisely when $n\equiv8\bmod9$, giving the first case. Otherwise both first levels consist only of the doubles. Put $x=2B$ and $y=2A$. Then

$$x+1=(4n+1)/3,\qquad y+1=4n+1.$$

Take $h=v_3(4n+1)-1$. After the initial doubling, the lemma gives the first difference $h+1$ levels later, with the extra preimage on the $A$ side. This proves the formula.

## All the records

As in the question, give a fork the score $\alpha(n)=1+k$ and a nonfork the score 1. For $j\ge2$ the formula yields

$$\alpha(n)\ge j+2\quad\Longleftrightarrow\quad 3^j\mid4n+1.$$

Indeed, divisibility by 9 already forces $n\equiv2\bmod9$. Hence $N_r=(9^r-1)/4$ has score $2r+2$ for $r\ge1$. To beat that score requires

$$4n+1=3\cdot9^r q,\qquad q\equiv3\pmod4.$$

As $q$ is positive it is at least 3, so $n\ge N_{r+1}$. Equality is attained there. Since the first nontrivial record is $N_1=2$, these are all of them. In particular $N_{r+1}=9N_r+2$.

## Recovering the original triples

Erase the labels on the directed shortcut graph. Each vertex has either one or two children, meaning incoming neighbors. A unique child must be the double. At a fork, compare the two inverse counts until they first differ.

* If they differ at level 1, the **smaller** side is the double.
* If they first differ later, the **larger** side is the double.

This identifies the doubling function $D$ from the shortcut arrows alone. For an arrow $x\to y$ of $C$, the ordinary step from $x$ goes to $y$ if $x=D(y)$, and to $D(y)$ otherwise. Taking two successive ordinary arrows recovers every unordered three-node edge. By [triple rigidity](Triples.md), every permutation commuting with $C$ is the identity. The records show that the number of levels required by the comparison has no constant upper bound.

## Lean proofs

* [InverseCounts](../Collatz/InverseCounts.lean) proves membership, absence of duplicates, the recurrence and `level_period`.
* [FirstSplit](../Collatz/FirstSplit.lean) proves `level_break`, `first_split` and `inverse_branches_differ`.
* [Champions](../Collatz/Champions.lean) proves `high_score_iff`, `palcoux_score` and `champion_iff`. The definition excludes the vacuous initial record.
* [Restore](../Collatz/Restore.lean) proves `doubled_iff`, `restored_points` and `shortcut_rigidity`. The formalization includes zero, a separate fixed point with no positive preimage.

The proof addresses a local inverse question. Existence of the distinguishing level rules out the proposed inverse-count counterexample. It leaves global connectivity open.
