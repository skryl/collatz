# The limiting Walsh spectral sample of Collatz labels

Let $T$ be the shortcut Collatz map, $d=1-(\log_2 3)/2$. Let $f$ be a bounded real-valued invariant label, $f(Tn)=f(n)$. Write $h$ and $h_2$ for the natural means of $f$ and $f^2$, and assume $h_2>h^2$. This assumption would hold for the indicator of reaching one if there is any counterexample, by the positive-density result cited in [Linear forms](CollatzLinearForms.md). We do not assume that such a counterexample exists.

Take $x$ a positive integer and $n$ uniform on $[2^x,2^{x+1})\cap\mathbb Z$. Write $\omega_j$ for its bit of value $2^j$, $0\le j<x$. Consider the Walsh coefficients
$$
       \widehat f_x(S)=\mathbb E_n f(n)(-1)^{\sum_{j\in S}\omega_j},
           \qquad S\subseteq\{0,\ldots,x-1\}.
$$
For large $x$ the spectral sample is a random **nonempty** set $S_x$ with
$$
         \Pr\{S_x=S\}=\frac{|\widehat f_x(S)|^2}
                                 {\operatorname{Var}_n f(n)}
                    \qquad(S\ne\varnothing).
$$
Indeed $\operatorname{Var}_n f(n)\to h_2-h^2$ and Parseval gives the normalization.

**Theorem.** For standard Brownian motion $W$ on $[0,1]$ put
$$
          \mathcal Z=\{t\in[0,1]: W(1-t)=0\}.
$$
In the Hausdorff metric on nonempty compact subsets of $[0,1]$,
$$
             \{j/x:j\in S_x\}
                 \quad\Longrightarrow\quad
        \mathcal K=\bigcup_{t\in\mathcal Z}[t,\min(1,t/d)].          \tag{1}
$$
The limiting random set is the same for every such label. It is almost surely a finite union of nondegenerate closed intervals, bounded away from zero and containing one. Its least element has the arcsine law. The interval conclusion in this topology does not assert a positive limiting density of sampled bits within any interval.

The input is the Brownian count projection of [Prefix patterns](CollatzPrefixPatterns.md), PP. We use also its references SC (smooth curves), RP (rotation profile), and CS (critical sets). Like PP, the argument uses the $p$-adic Subspace Theorem.

## 1. Several blocks of hidden digits

Take disjoint intervals $[a_i,b_i]$ of positive length in $[0,1]$, in increasing order with strictly positive intervening gaps. Conceal the binary digits
$$
                     \lfloor a_i x\rfloor\le j<\lfloor b_i x\rfloor
$$
and reveal all other digits. Given the revealed digits, sample any fixed number of independent copies of $n$. Define the set of times
$$
                  U=\bigcup_i[d a_i,b_i].                          \tag{2}
$$
We describe the limit of the joint labels in these samples. The experiment extends to joint systems of the affine and critical-block tests in PP §§1–2 with $I=[1,2]$ and $X=2^x$.

For a binary label use the particle prescription of PP §2, with the following switching rule.

* During $U$, different copies of $n$ evolve independently. Within each copy the particles for one affine form evolve by ordinary coalescence.
* On the complement of $U$, form a common system from all the current particles for that affine form and evolve by coalescence.
* Distinct affine forms in the nonresonant family evolve independently throughout. At transitions from common to independent evolution give each copy the current positions of its own particles, without keeping their future motion tied to another copy even if they are currently at equal positions. Use variance rate $1/(4d^3)$. At time one assign independent colors of the appropriate law to distinct survivors within each system.

For critical block tests take the dense-grid limit as in PP. For a finite-valued invariant label use its finite color law at each final survivor, as follows also from the proof below. Arbitrary bounded real-valued labels are handled by uniform approximation by finite-valued labels.

### 1.1. Removing a block at its upper end

Give all samples the same additional independent real fractional part, uniform on $[0,1)$. Use the initial angular reduction of PP §4 on the marginals, beginning at depth $V_0=0$ for single sites and $V_0=O(\sqrt x)$ for fixed finite grids of critical blocks. At each successive depth $V$ we test (4) there at fixed indices. In particular the real arguments before flooring have absolute slopes comparable to $2^{-V}$, and every underlying sample is uniform real on the full octave. Multipliers and translations in an affine test are as in PP, so the constants are uniform for each fixed family. We detail the changes in the projection.

Fix a small $\delta>0$ less than one fourth of each length $b_i-a_i$. At depth $V=\lfloor(b_i-\delta)x\rfloor$, for each block with $b_i<1$, replace that block of digits in every copy by the same fresh uniform block, independently of all the former data. For one angular test the first floored argument has atom bound $O(2^{V-x})$. Given the original sample, the second is within $O(2^{b_i x-V})$ and has conditional atom bound $O(2^{V-b_i x})$. Indeed the new real progression has step comparable to $2^{a_i x-V}=o(1)$ and length on the real line comparable to $2^{b_i x-V}$. Summing the fair pair estimate as in SC (5), by the integer shift using $\lfloor(x-V)/2\rfloor$ low bits, gives an error
$$
                  O\left(\sqrt{\frac{1+b_i x-V}{x-V}}\right)
$$
in mean absolute label difference. This tends to zero in the successive limits $x\to\infty$, $\delta\downarrow0$. Each such error is paid just once per test at the end of that block. The data now have exactly the law with one fewer hidden block. No conditioning on agreement of the labels is used.

### 1.2. Evolving while a block is the lowest hidden block

While $[a_i,b_i]$ is the lowest hidden block, increase $V$ up to $\lfloor(b_i-\delta)x\rfloor$, using a common system until $V$ reaches $\lfloor d a_i x\rfloor$ and independent systems thereafter. If the current depth is already beyond this split point take independent systems throughout this part. All comparisons are at fixed $\delta$. Take steps $v\asymp x$ with a limiting ratio to $x$ as in PP §5, small enough there with both $b_i-a_i$ and $\delta$ as margins, for example $v<d\delta x/1000$. The endpoints of these steps can include the split exactly. Rounding costs and $V_0=o(x)$ have no effect on a positive limiting duration. One may take $\delta$ away from finitely many coincidences of the ends with positive split points.

The single-replica calculation of PP §5.1 applies on each real marginal. To see the common-system rule, note that the real replicas differ by multiples of $2^{\lfloor a_i x\rfloor}$. Thus for the one or two auxiliary common shifts of PP, the words on every replica may be evaluated using the same underlying sample of $n$ with the shared fractional part. Indeed through $D=\lfloor v/d\rfloor$ steps the two words for a fixed test differ at most in the last $o(x)$ letters, since its denominator exponent in PP (4) is $V/d+O(\sqrt x)$ and $(V+v)/d\le a_i x+O(1)$. These last centered increments are negligible by the marginal binomial bound, as in PP §5.2.

Here the angular indices can differ between replicas because of an earlier independent period. To handle this, replace each underlying sample by the first as just described for the **same** index under comparison, and apply PP §5.1 to this one sample carrying the whole combined list of indices. This uses the exact proportionality within a list of one affine form. It gives the claimed common coalescing system even when the angular indices were unequal. The same argument applies to the two-shift experiment.

For independent evolution, condition on all digits except the currently lowest hidden block, including the shared fractional part in the conditioning. In each replica this gives a progression of step $M=2^{\lfloor a_i x\rfloor}$ and count $H=2^{\lfloor b_i x\rfloor-\lfloor a_i x\rfloor}$. Apply PP §3 independently in each replica at $t=3D$, since
$$
     P=V/d+O(\sqrt x)\ge\lfloor a_i x\rfloor-o(x),
       \qquad HW\asymp 2^{b_i x-V}\ge 2^{\delta x}
$$
in its notation, up to fixed constants in the last comparison. Therefore PP §5.3 gives the required independent count laws, again including both auxiliary shifts.

For the label update in PP §5.4 the common real shift of size at most $2^{V+v-(\log x)^2}$ changes the sampling law by $o(1)$ in total variation. To see this first reduce addition modulo $2^{\lfloor b_i x\rfloor}$ in every sample. The real low part below position $\lfloor a_i x\rfloor$ is uniform and shared. The translation rotates it and adds the same integer carry to the independent uniform digit blocks modulo their size. Hence the joint law is exactly preserved by reduced addition. An unreduced carry past the top of the block costs $O(2^{V+v-b_i x})$ per copy by the real marginal, which is negligible. All other bounds in that label update are marginal or follow from the two-shift experiment, as required.

### 1.3. Concluding the switching rule

When the last block ends below 1, after its removal all copies have a single shared uniform sample. Apply SC §3 to all tests together at the current height, absorbing the large common integer index into the phase as in PP §6. This gives common coalescence for the rest of the time. If instead $b_i=1$ for the last block, at $V=\lfloor(1-\delta)x\rfloor$ replace the real part below position $\lfloor a_i x\rfloor$ independently in every replica. This alters the real angular inputs by $O(2^{a_i x-V})=o(1)$ and thus the floors with negligible probability by the marginal estimates. The resulting replicas are independent real samples and SC §3 gives independent continuations to time one.

Taking $x\to\infty$ at fixed $\delta$ gives these Brownian rules up to the errors of §1.1, by the same uniform compact estimates as in PP §6. In particular all approximating paths are constructed from the Brownian update without conditioning the binary inputs on the intermediate count boxes. The errors at the removal dates are bounded uniformly over the angular indices, and are averaged under probability weights. Let $\delta\downarrow0$. Finite systems are continuous in their initial data and time durations by RP §5, with one proviso for final colors, that a final interval of common coalescence of positive length should not shrink to zero. Here the final period has a fixed positive limiting duration, and the second limiting experiment when $b_i=1$ simply continues the independent motions. Hence the finite color probabilities converge by the Brownian meeting-time argument. The independent periods in the limit occupy exactly (2), since on the interval $[b_{i-1},b_i]$ they begin at $\max(b_{i-1},da_i)$, with $b_0=0$.

For finite colors the argument is unchanged. Use indicators for each required color. At a surviving position shared by several tests use the product of those indicators, and in terminal box averaging use its mean. This gives exactly the stated color rule, since the only repeated-site identity used in RP §5 is evaluation at the same argument. Finally critical blocks are approximated in mean absolute error on each marginal by the tests of SC §5, so one can take the dense-grid limit after both preceding limits. This proves the switching assertion.

## 2. Duality for a pair

For two replicas let $D$ be the absolute difference of the Brownian positions of their single sites, divided by $\sqrt2/(2d^{3/2})$. It starts at zero. During $U$ it is standard Brownian motion reflected at zero. During the complementary times it is standard Brownian motion absorbed at zero. These are successive transition kernels acting on the current difference. In the common periods an initially zero difference stays zero, whereas in the independent periods it starts moving afresh. The labels agree by sharing a survivor exactly on $D(1)=0$ up to null events of accidental exact contact at the end of an independent period. Distinct survivors receive independent labels, which may also have equal values.

We claim
$$
        \Pr\{D(1)=0\}=\Pr\{\mathcal Z\cap U=\varnothing\}.           \tag{3}
$$
Here is a finite-kernel proof. Denote the reflected and absorbed transition kernels over a positive time $t$ by $P_t$ and $A_t$. For $r,s\ge0$ one has
$$
   P_t(r,[0,s])=A_t(s,(r,\infty)),\qquad
   A_t(r,[0,s])=P_t(s,(r,\infty)).
$$
Indeed, with $\Phi$ the standard normal distribution function, both sides of the first identity equal $\Phi((s-r)/\sqrt t)-\Phi((-s-r)/\sqrt t)$ by reflection. The second follows by complementation and swapping $r,s$.

Start with the test $\mathbf1_{\{D(1)\le0\}}$ and integrate successively backward. These identities move each kernel to a dual motion in reverse order, with $P_t$ and $A_t$ interchanged. Importantly a dual zero atom after a step is **killed**, since the dual inequality is strict and the primal position is always nonnegative. For each surviving comparison with a positive dual position $s$, the next primal transition has no atom at $s$, so the strict comparison on its output can be replaced by the weak one to continue the calculation. At the end every surviving dual position is positive, hence exceeds the primal initial value zero.

Thus the desired probability is survival from zero in a reflected Brownian motion killed on touching zero during the time intervals $1-U$. Its paths can be taken as $|W|$ until that killing time, since reflected and absorbed transitions have the same law until first hit. An initial killing interval kills immediately, as it should, and times at positive deterministic boundaries have zero probability of a hit exactly there. This proves (3).

## 3. The limiting compact set

Let $J_x$ be the set of concealed bit positions in §1 and let $\mathcal D$ denote the revealed bits. Walsh projection and two independent conditional samples $n,n'$ give
$$
 \Pr(S_x\cap J_x=\varnothing)
   =\frac{\mathbb E f(n)f(n')-(\mathbb E f(n))^2}
                    {\operatorname{Var} f(n)}.
$$
For finite colors, §1 gives limiting numerator $(h_2-h^2)\Pr(D(1)=0)$. Approximate any bounded real label uniformly by rounding to a finite partition of its range, a procedure preserving invariance. Hence the ratio converges to (3) also in this generality. By the definition of $\mathcal K$, that probability is exactly
$$
              \Pr\left(\mathcal K\cap\bigcup_i[a_i,b_i]
                                =\varnothing\right).               \tag{4}
$$

The set $\mathcal K$ is compact, for example by projecting the closed set of pairs $(t,u)\in\mathcal Z\times[0,1]$ with $t\le u\le t/d$. Fix a mesh of equal subintervals of $[0,1]$. For any union of these intervals use (4), joining adjacent ones, and the corresponding disjoint bins of bit positions using the floors in §1. Thus the joint law of the occupied bins converges by inclusion-exclusion to that of the closed mesh intervals met by $\mathcal K$. There is no need to assign shared boundary points to a particular side in the latter count. The set of centers of all occupied intervals approximates the corresponding sampled set in Hausdorff distance to within the mesh plus $1/x$, and similarly for the limit. Taking arbitrarily fine fixed meshes proves (1) by testing bounded Lipschitz functions.

Almost surely $\min\mathcal Z>0$ since $W(1)\ne0$. The probability it exceeds $u\in(0,1)$ is the probability of no zero after $1-u$, which equals $(2/\pi)\arcsin\sqrt{1-u}$ by the Brownian last-zero law. For example this also follows by reflection from the probability $|W(1-u)|>|G|\sqrt u$ with an independent standard normal $G$. This minimum equals $\min\mathcal K$. There are zeros in $\mathcal Z$ arbitrarily close to one from the left almost surely by Brownian regularity at zero. Hence $\mathcal K$ contains a full terminal interval. Every other component has length at least $(1/d-1)\min\mathcal Z>0$ by construction. This proves the remaining assertions.
