# How much information is in an unordered triple?

Consider the positive integers with just the relation

$$
H(x,y,z)\iff x,y,z\text{ are distinct and }\{x,y,z\}
  =\{n,T(n),T^2(n)\}\text{ for some }n>0.
$$

The observer sees equality of vertices and this relation. No vertex is marked as 1, no edge has a distinguished first vertex and no multiplicities are supplied. In particular the three copies of $\{1,2,4\}$ count once. This is [Triple](../Collatz/Incidence.lean).

**The arrows are recoverable.** [points_iff](../Collatz/Orientation.lean) constructs a relation using only incidences and equality and proves that it is exactly $y=T(x)$ for $x>0$.

**The only symmetry is the identity.** [triple_rigidity](../Collatz/Rigidity.lean) proves that a permutation preserving $H$ in both directions fixes every integer. In the Lean representation the isolated placeholder 0 is forced to be fixed too.

Neither result assumes connectivity. In particular the second theorem rules out any symmetry exchanging two hypothetical components. It does not rule out two nonisomorphic components.

## 1. Recover ordinary neighbors

Call two vertices *shared* if they have two different third vertices completing a triple. The first test for neighbors is this shared-pair test.

* A nonadjacent pair in a triple can occur only at the two ends. Two distinct triples using it would require a four-step return. The four successive parity cases exclude $T^4(n)=n$ for positive $n$.
* For $n>2$ the edges at $n$ and $2n$ witness that $n,T(n)$ are shared. Their third vertices $T^2(n)$ and $2n$ differ.
* Exactly one positive vertex belongs to no shared pair. It is 1. Its sole incident edge is $\{1,2,4\}$, and both of its partners really are neighbors.

Thus $x,y$ are one ordinary step apart exactly when they are shared or they occur together and one of them belongs to no shared pair. See [neighbor_iff](../Collatz/Incidence.lean).

## 2. Orient the recovered neighbors

At a vertex $x$ with three neighbors, two must be predecessors. Distinct predecessors cannot occur together in a triple, since that would force a fixed point or a two-step return. Each predecessor does occur with $x$ and the outgoing neighbor $T(x)$.

The two rules defining [Points](../Collatz/Orientation.lean) are therefore sound.

1. Given three neighbors, if two never occur together in any triple, direct $x$ toward the third.
2. Once $x$ points to $y$, direct every other neighbor of $x$ toward $x$.

They suffice everywhere. For odd $u$, the vertex $3u+1$ has both $u$ and $2(3u+1)$ as predecessors. Its arrow is detected by the first rule, and the second detects the arrow from $u$. Induction on factors of two handles every even input. This requires no information about what happens after the local fork.

## 3. Recover the labels under any symmetry

Let $f$ be an incidence permutation. The rules force $T(f(x))=f(T(x))$. A vertex has two predecessors precisely in residue class 4 modulo 6. Where the predecessor is unique, $f(2x)=2f(x)$.

The first fork looking back from $x$ occurs at distance zero or two if $x\equiv1\pmod3$, at distance one if $x\equiv2\pmod3$, and never if $3\mid x$. Thus $f$ preserves residues modulo three.

For $3\nmid x$ we prove $f(x)\equiv x\pmod{3^d}$ for every $d$. To lift one digit, use a fork $x=3q+1$ with odd $q$. Write $f(x)=3q'+1$.

* When $3\nmid q$, the two predecessor pairs are $\{2x,q\}$ and $\{2f(x),q'\}$. The induction hypothesis gives equality of their unordered residues with multiplicities modulo $3^d$. The even terms already match modulo $3^d$. Cancel them to obtain $q'\equiv q\pmod{3^d}$, even if $f$ exchanged the two predecessors. This gives the extra digit at $x$.
* When $3\mid q$, the two predecessors are distinguishable modulo three. The even predecessor must map to the even predecessor, and the next doubling is unique. Hence $f(4x)=4f(x)$. The odd predecessor of $4x$ is $4q+1$, coprime to three. Apply the first case and cancel the two doublings.
* At a unit that is not a fork, at most two unique doublings reach one. Cancel these doublings modulo the odd modulus.

Taking the modulus larger than both labels gives equality. An odd multiple of three has a fixed successor and a fixed even sibling, so it is fixed too. Even multiples of three follow by induction through unique predecessors.

## Why three?

Among consecutive windows, three is the only length guaranteeing distinct entries everywhere and two common vertices in successive windows. Shorter windows lose the overlap. Longer windows repeat a vertex on the known three-cycle. For connectivity alone every length at least two gives the same partition. [Arity](../Collatz/Arity.lean) proves the comparison, including after removing an initial segment. The model used throughout remains $H$.
