# A deterministic projection for three biased trajectories

We use the stationary bias method of [Full entropy](CollatzFullEntropy.md), §§2–4. We give all details for the projection step, in particular the removal of the information about the transverse coordinate.

## 1. Triple motion and statement

Take a stationary ergodic two-sided realization of the following chain on $\mathbb Z_2^4$. Denote the levels by $S=(s,k)$, and the normalized offsets by $Z=(z,w)$. Conditional on the state draw $a$ with probability $p_{z\bmod2}\in(0,1)$ of one. Write
$$
    b=a\oplus(z\bmod2),\qquad c=a\oplus(w\bmod2),
$$
where $\oplus$ is addition modulo two. Update by
$$
 \begin{aligned}
     s'&=s+b-a,& 2z'&=3^a z+3^{-s'}b-a,\\
     k'&=k+c-a,& 2w'&=3^a w+3^{-k'}c-a.
 \end{aligned}
$$
We use the continuous extension of integer powers of three to exponents in $\mathbb Z_2$. Use subscripts for times. For $r$ steps starting at time zero denote the parity words by $A,B,C$ and counts by $u,v,l$. Let $C_D$ be the affine numerator of a word $D$ obtained from zero by $x\mapsto3^e x+e2^i$ at bit $e$ of index $i$, starting at index zero. Thus
$$
\begin{aligned}
 S_r&=(s_0+v-u,k_0+l-u),\\
 2^r Z_r &= 3^u Z_0+F,\qquad
        F=(3^{-s_r}C_B-C_A,\ 3^{-k_r}C_C-C_A).
\end{aligned} \tag{1}
$$
Write $H$ for Shannon entropy in bits and $[X]_h=X\bmod 2^h$ in any dimension.

**Theorem.** Suppose the marginal of $s$ is absolutely continuous with respect to binary Haar measure. If the conditional law of $Z$ given $S$ is not product Haar almost surely, in the sense that the product Haar identity fails on a set of positive probability, there is a deterministic primitive vector $A_*=(\alpha,\beta)\in\mathbb Z_2^2$ such that for every fixed $L\ge1$,
$$
             H([A_*\cdot F]_{\lceil Lr\rceil}\mid S_0,Z_0,u,v,l)
                                     =o(r).                         \tag{2}
$$
Primitive means at least one coordinate is a unit. The vector depends at most on the stationary law. The argument also works if the strictly interior branch probabilities depend on both offset parities.

The conditional word law given $S_0,Z_0$ depends only on $S_0,[Z_0]_r$. Indeed these data and the successive branch choices determine the parities through time $r-1$ by the update. Moreover $[F]_r$ is known given $[Z_0]_r,u$ by (1).

We shall use the lower bound
$$
         H([F]_{6r}\mid S_0,Z_0,u,v,l)\ge h_*r-o(r),              \tag{3}
$$
where $h_*>0$ is the minimum entropy of the branch coin. Here is the verification. Outside a set of $s_0$ of vanishing probability the first coordinate of $[F]_{6r}$ distinguishes all branch words at fixed counts. If two choices differ then their words $A$ differ and their words $B$ differ, since at the first changed branch both bits flip. Numerators of fixed length and count determine the words by peeling off the initial bit, read from parity. The formula gives $0\le C_D<2^{2r}$ by induction. A collision therefore forces
$$
                     3^{-s_0-v+u}U=V\bmod 2^{6r}
$$
for nonzero signed integers of absolute value below $2^{2r}$.
For common valuation $j$ there are $O(2^{4r-2j})$ pairs and each congruence has Haar measure $O(2^{j-6r})$ by the order of $3$ modulo powers of two. Summation even over all counts costs $o(1)$ in Haar measure, hence also in the marginal. By the chain rule the conditional word entropy is at least $h_*r$ before revealing the counts. Those cost $O(\log r)$ bits, and the exceptional levels cost $o(r)$, proving (3).

## 2. Stationary high digit biases

For a binary integer or vector $D$, write $D[h:h+m]$ for its window of $m$ binary digits starting at $h$, with position zero least significant. Let $P_{t,h,m}$ denote the conditional law of $Z_t[h:h+m]$ given $S_t,[Z_t]_h$. All distributions and conditional entropies in the proof concern finite alphabets even when the conditioning data are infinite. Use the expected conditional entropy convention.

For a primitive $u_0\in(\mathbb Z/2^m)^2$ define
$$
     b_{u_0}(p)=\sum_{a\bmod 2^m,\ a\ \mathrm{odd}}|\widehat p(a u_0)|^2,\qquad
     D_{t,h}=b_{u_0}(P_{t,h,m}),\qquad d_h=\mathbb E D_{0,h}.
$$
The Fourier coefficient here is the expectation of $\exp(2\pi i\,a u_0\cdot x/2^m)$ under $p$. Dependence on $m,u_0$ is suppressed. We identify primitive vectors up to unit multiples and call each equivalence class a direction. The function $b_{u_0}$ is invariant under translations and scalar multiplications by units.

For $h\ge r$ condition on $S_0,[Z_0]_h$ and the words through step $r$. The words reveal nothing further about $Z_0$. The output data $S_r,[Z_r]_{h-r}$ are determined, and the conditional output window law is a scalar affine permutation of $P_{0,h,m}$.
Conditioning on the output data alone averages these permuted laws to $P_{r,h-r,m}$. In particular $e_h=H(Z_0[h:h+1]\mid S_0,[Z_0]_h)$ is nonincreasing in $h$ by concavity and stationarity. The projection identity for the vector of the indicated Fourier coefficients gives
$$
         d_h\ge d_{h-r},\qquad
     \mathbb E|D_{0,h}-D_{r,h-r}|^2\ll_m d_h-d_{h-r},              \tag{4}
$$
since its squared Euclidean norm is Lipschitz on the bounded set of values. Consequently
$$
          D_t^*=\lim_{h\to\infty}D_{t-h,h}\quad\text{in }L^2,
           \qquad \mathbb E|D_{0,h}-D_h^*|\longrightarrow0.        \tag{5}
$$
The Cauchy property follows from (4) and stationarity, since $d_h$ has a limit. These variables form a stationary ergodic sequence as a factor of the given process.

Call a direction present if $\lim d_h>0$. For each present direction and $\epsilon>0$ there exist $K,\eta>0$ with
$$
       \Pr\left\{\sum_{i=0}^{K-1}D^*_{h+i}<\eta\right\}<\epsilon
                                \qquad\text{for every }h .          \tag{6}
$$
Indeed almost surely positive indices recur by ergodicity, giving this first for the event of vanishing sum with $K$ large and then with a small positive threshold. We next use (6) to restrict the directions.

## 3. At most one direction at each precision

Fix $m$ and a present direction $u_0$. For $h\ge r$ put
$$
   \mathcal B_h=(S_0,[Z_0]_r,u,v,l,[F]_h)
$$
and let $U_h$ be the entropy of the random conditional distribution of $[u_0\cdot F[h:h+m]]_m$ given $\mathcal B_h$. We will show
$$
                     \sup_{h\ge r+\sqrt r}\mathbb E U_h=o(1).
                                                                    \tag{7}
$$

Fix $K$ and put $M=m+K$. Condition on $\mathcal B_h,[Z_0]_h$. The input windows of $3^u Z_0$ and $F$ of length $M$ beginning at $h$ are conditionally independent. Indeed the word law uses only $S_0,[Z_0]_r$. Their laws $p,q$ are a scalar affine permutation of $P_{0,h,M}$ for the first and the law given just $\mathcal B_h$ for the second. The output data $S_r,[Z_r]_{h-r}$ are determined. Hence
$$
   0\le\mathbb E[H(p*q)-H(p)]
                 \le\sum_{i=0}^{M-1}(e_{h-r+i}-e_{h+i})=o(1)      \tag{8}
$$
uniformly for $h\ge r+\sqrt r$. The convolution is on $(\mathbb Z/2^M)^2$ with any fixed carry into the output window immaterial. The upper bound follows by conditioning on the output data alone, and the lower by concavity.

For $0\le i<K$ let $V_i(p)$ be the expectation under $p$ of $b_{u_0}$ of the conditional $m$-digit law beginning at $i$, given its preceding $i$ digits. This is a continuous function of $p$ including zero parent probabilities because each term is bounded times its parent probability. It is unchanged by scalar affine permutations, which permute the lower words and act affinely on each window.

If $H(p*q)=H(p)$ and the projection of $q$ modulo $2^m$ along $u_0$ is not deterministic, strict concavity implies that $p$ is invariant under translation by a difference $v_*$ of support points of $q$ with $u_0\cdot v_*\ne0\bmod 2^m$. In particular it is invariant under $2^i v_*$. This translation leaves the lower $i$ digits fixed and translates the next $m$ by $v_*$.
Thus every conditional Fourier coefficient at a unit multiple of $u_0$ vanishes. This shows the continuous nonnegative product of the projected entropy and $\sum_{i<K}V_i(p)$ vanishes when the gain is zero. By compactness and (8),
$$
           \mathbb E\left[U_h\sum_{i<K}D_{0,h+i}\right]=o(1).
$$
Here we conditioned on the same data and used the invariance of $V_i$, with the lower-word conditional distributions computed under the input law. The same holds with $D^*_{h+i}$ by (5). Applying (6) and $U_h\le m$ gives $\mathbb E U_h\le m\epsilon+o(1)/\eta$, proving (7).

Two distinct present directions at precision $m$ would have determinant of valuation less than $m$. Indeed a primitive vector can be completed to a basis, and a primitive dependent vector of determinant zero modulo $2^m$ is a unit multiple. The two projections together would therefore determine both parities of $F[h:h+m]$, by the adjugate identity. By (7) the conditional entropy of these two parities given $\mathcal B_h$ would be $o(1)$ throughout $h\ge r+\sqrt r$. Sum to $6r-1$ with the first $O(\sqrt r)$ terms bounded trivially. Since $[F]_r$ is known and full $Z_0$ gives no extra information, this contradicts (3) by the chain rule.

## 4. Removing the transverse data

If no direction at precision one is present, (4) gives the uniform conditional digit law at every position, hence product Haar given the levels. Under the hypothesis of the theorem, there is thus a present direction at precision one for the two offsets together.

Every present direction at precision $m$ lifts to some present direction at precision $m+1$. Otherwise the corresponding conditional $m$-digit Fourier coefficient given one additional lower digit vanishes at every $h+1$. Indeed for the $(m+1)$-digit law at $h$, the Fourier coefficients at **all** lifts vanish by (4). Multiplication by characters on the lowest digit realizes these lifts.
Fourier inversion on that digit gives the asserted vanishing, contradicting presence. The unique directions therefore define a fixed primitive $A_*\in\mathbb Z_2^2$, normalizing a fixed odd entry to one at every precision.

Write $Y=A_*\cdot Z$ and choose a complementary coordinate $X$ so the change of coordinates is invertible over $\mathbb Z_2$. For $h,j\ge0$ set
$$
      E_{h,j}=H(Y_0[h:h+1]\mid S_0,[Y_0]_h,[X_0]_j).
$$
Since the sole direction at precision one is along $Y$, we have
$$
                      e=\lim_{h\to\infty} E_{h,h}<1.              \tag{9}
$$
In fact this conditional digit is uniform exactly when its nontrivial Fourier coefficient vanishes, so a positive limiting mean square gives strict deficiency by compactness or Pinsker. The limit exists by the conditioning argument in §2.

In fact we have the exact independence
$$
                  X_0\text{ is Haar given }(S_0,Y_0).             \tag{10}
$$
For any precision $m$, every primitive Fourier coefficient nontrivial on the $X$ coordinate is off the unique direction, hence vanishes **already at $h=0$**, by monotonicity in (4). For a nonprimitive coefficient divide the frequency vector by its common power of two and use the same argument at the shorter precision. Thus conditional on $S_0$ the joint finite-dimensional laws are products with the uniform $X$ factor. Fourier inversion and increasing precision prove (10). In particular $E_{h,j}=E_{h,h}$ even at $j=0$.

Put $G=A_*\cdot F$ and
$$
                  \mathcal C_h=(S_0,[Z_0]_r,u,v,l,[G]_h),
                           \qquad h\ge r .
$$
Let $U'_h$ be the entropy of the conditional law of the bit $G[h:h+1]$ given $\mathcal C_h$. We show that $\mathbb E U'_h=o(1)$ uniformly for $h\ge r+\sqrt r$.

Use the same argument as in §3, now conditioning on $\mathcal C_h,[Y_0]_h$ and working in the one-dimensional group. For any fixed window length $K$, the law of $(3^uY_0)[h:h+K]$ under this conditioning is a scalar affine permutation of the law of $Y_0[h:h+K]$ given $S_0,[Y_0]_h$. Indeed the word law uses only $S_0,[Z_0]_r$ and the remaining $X$ information drops by (10). This window is conditionally independent of $G[h:h+K]$, whose law only needs $\mathcal C_h$. The data determine $S_r,[Y_r]_{h-r}$, so the mean entropy gain in the convolution is bounded by
$$
                   \sum_{i=0}^{K-1}
                  (E_{h-r+i,0}-E_{h+i,0})=o(1).
$$
If the gain vanishes and the incoming noise bit has positive entropy, the first window law must be invariant under translation by an odd number, hence uniform. By the same compactness argument as in (8) we get
$$
                   \mathbb E\left[U'_h\sum_{i<K}D_{0,h+i}\right]
                                   =o(1)
$$
with $D$ for the direction of $A_*$ at precision one. Indeed by (10) the corresponding conditional bit biases of $Y$ given its own lower digits and $S_0$ are just those used in (4), even though the transverse data above precision $r$ are now absent. Using (5)–(6) proves the assertion about $U'_h$.

Finally $[G]_r$ is known given the initial state and the counts. Conditional on these data the individual chain-rule entropies above position $r-1$ are exactly $\mathbb E U'_h$, since the word law uses only $S_0,[Z_0]_r$. Bounding the first $O(\sqrt r)$ positions trivially and summing proves (2).

## 5. The projection theorem for any finite number of trajectories

More generally fix $d\ge2$, use $d$ levels and offsets and let the common first parity have strictly interior probabilities depending on the offset vector modulo two. The remaining $d$ parities are its XOR with each corresponding offset parity. Use the update of §1 in each coordinate, with the corresponding parity in place of $b$ and level in place of $s$. In (1) take $F_i=3^{-s_{i,r}}C_{B_i}-C_A$, where $s_{i,r}$ is level $i$ at time $r$ and $B_i$ is that parity word. Let $\mathbf u$ denote all $d+1$ counts. Assume a stationary ergodic law with at least one level marginal absolutely continuous with respect to Haar.

**Finite-dimensional projection theorem.** If the product Haar identity for the offsets conditional on all the levels fails, there is a deterministic primitive $A_*\in\mathbb Z_2^d$ such that
$$
           H([A_*\cdot F]_{\lceil Lr\rceil}\mid S_0,Z_0,\mathbf u)
                          =o(r)\qquad(L\ge1\text{ fixed}).          \tag{11}
$$
Indeed a fixed invertible linear change of the offset coordinates over $\mathbb Z_2$ splits them into $(Y,X)$ of dimensions $j,d-j$ with $1\le j<d$, so that $X$ is product Haar given $(S,Y)$ and the vector projection of the noise to $Y$ satisfies (11).

Here is the proof. Formula (3) holds as written with all counts by using the one absolutely continuous level. The direction argument of §§2–3 through (7) applies without change on $(\mathbb Z/2^m)^d$, since the scalar in (1) is the same on all coordinates. In particular, for every present direction at any fixed precision the entropy of the projected incoming window conditional on the whole lower noise vector and the initial data is $o(1)$ uniformly for $h\ge r+\sqrt r$.

A present direction at precision one exists, and every present direction lifts as in §4 using Fourier inversion on the lowest vector digit.
Conversely reducing any present direction to a lower precision preserves presence. Indeed if a reduced coefficient vanished at every height, conditioning on the initial digits of the longer window up to the shorter final window would force the original coefficient to vanish. More explicitly the character on the longer window becomes a fixed phase times the reduced character on the final window. Monotonicity (4) ensures vanishing at every height for an absent direction.

Let $V$ be the span over $\mathbb Q_2$ of all primitive vectors present at every precision, and put $j=\dim V\ge1$. The preceding lifting argument means every finite present direction has a representative coming from one of these vectors. Select independent such vectors $v_1,\dots,v_j$ spanning $V$. Choose an invertible matrix over $\mathbb Z_2$ with first $j$ rows spanning $V$ over $\mathbb Q_2$. To see existence, move a primitive vector to the first basis position by elementary invertible operations. Subtract multiples to remove that coordinate from the remainder of the subspace, normalize one nonzero remaining vector to be primitive and iterate. Write the new coordinate map as
$$
                            Z\mapsto (Y,X)=(PZ,QZ).
$$
Every primitive Fourier coefficient nontrivial on $X$ is absent, since all present directions lift to vectors in $V$, whose coefficients in this basis are integral and vanish in the transverse coordinates. As in (10), $X$ is exactly product Haar given $S,Y$.

Write $v_i=b_i P$ with primitive row $b_i\in\mathbb Z_2^j$. Fix $m$ larger than the valuation of the determinant of the square matrix of the $b_i$. Apply the scalar reconditioning of §4 to the **vector** $Y$, with $G=PF$ and
$$
             \mathcal C_h=(S_0,[Z_0]_r,\mathbf u,[G]_h).
$$
In this change of variables each present direction $v_i$ at precision $m$ gives a present direction $b_i$ for the window law of $Y$ given $S$ and its own lower digits.
Indeed, conditional on $S$ and all lower digits the new window is a linear image of the old one up to a known translation, and revealing lower digits of $X$ makes no difference to the $Y$ law. Thus the corresponding squared Fourier sums are exactly those already used in (4)–(6).

Condition on $\mathcal C_h,[Y_0]_h$. Independence of the $Y$ and $G$ input windows and removal of the first $r$ transverse digits from the $Y$ law follow as in §4. The output data $S_r,[Y_r]_{h-r}$ are determined. The entropies of a $Y$ digit given $S$ and its own preceding digits are nonincreasing by the same conditioning as for $e_h$, using transverse independence. Therefore (8) holds for the new windows and the argument proving (7) gives
$$
         H([b_i\cdot G[h:h+m]]_m\mid\mathcal C_h)=o(1),
                     \qquad h\ge r+\sqrt r
$$
uniformly, for every $i=1,\ldots,j$. By the adjugate identity these projections together specify the whole parity vector of the window. Its conditional entropy is thus $o(1)$. The chain rule gives (11) for the whole vector $G=PF$. Necessarily $j<d$ by (3), since if $P$ is invertible this contradicts the lower bound at $L=6$. Taking any row of $P$ proves the theorem.
