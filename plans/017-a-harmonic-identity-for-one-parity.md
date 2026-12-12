# 017 · A harmonic identity for one parity

Working plan, 12 December 2026. [Index](README.md) · [Full program](001-full-collatz-conjecture.md) · [Previous plan](016-time-shifts-and-late-parities.md)

## 1. Target

Write $b_j(n)=2(T^j(n)\bmod2)-1$ for the signed parity after $j$ shortcut steps. A parallel approach to [plan 016](016-time-shifts-and-late-parities.md) studies a single parity using a local limit theorem for two entrance clocks. Try an independent direct proof in Lean. The target is
$$
 \tfrac14(\ln2-\tfrac12\ln3)(1-h)\le\liminf_m H_m
 \le\limsup_m H_m\le(\ln2-\tfrac12\ln3)(1-h),
 \qquad H_m=\frac1m\sum_{n=1}^{2^m}\frac{b_m(n)}n,
$$
where $h$ is the natural density of starts reaching 1. Thus one upper comparison, $\liminf_m H_m\le0$, would settle the conjecture. Seek a sharp formula for the contribution from each orbit component as well.

## 2. Sum a difference along the orbit

Use the normalized prefix sum $f_m(n)=(2Q_m(n)-m)/m$. For $m\ge1$,
$$
 f_m(Tn)-f_m(n)=(b_m(n)-b_0(n))/m .
$$
Sum with weights $1/n$ over $2A<n\le2B$, where $B=2^{m-1}$ and $A$ is a large fixed integer. The initial parity has bounded alternating sum. Split the other side according to parity. With $J_m(a,b)=\sum_{a<y\le b} f_m(y)/y$, the even contribution is $\tfrac12 J_m(A,B)$. The odd contribution uses $y\equiv2\bmod3$ in $(3A,3B]$ with weight $3/(2y-1)$. Bound the error on changing this to $3/(2y)$.

## 3. Remove the ternary restriction

Prove cancellation of the weighted progression error, uniformly in $m$, as $A\to\infty$. At each large prefix endpoint choose a shorter parity period by the [existing digit schedule](../formal/Collatz/MeanSchedule.lean). For all observations before the end of that period use the exact binary permutation on complete periods. For all later observations apply the [digit transfer](../notes/CollatzSyracuseDigits.md) to a bounded function of the endpoint. A prefix error of order $N/(\log N)^4$ is summable after partial summation against $1/n$. Avoid any unproved hypothesis on parity balance within the selected residues.

## 4. Evaluate the two ends

The predicted remaining difference is $L_m(A)-L_m(B)$ where $L_m(R)=J_m(R,2R)-\tfrac12 J_m(R,3R)$. At the upper end, use the complete-period second moment to get a bound tending to zero. At the lower end, replace $f_m$ on a fixed finite sample by its value at a chosen representative of each orbit component. For each fixed start the replacement error tends to zero by eventual agreement up to a time shift. The new function is invariant. Use [uniform means](../notes/CollatzNaturalDensity.md) to compare its harmonic averages on the two adjacent intervals. The coefficient is $\ln2-\tfrac12\ln3>0$.

Apply the [parity slope](../notes/CollatzParityTest.md) to failing starts and the alternating suffix to convergent ones. Keep the limits in the right order. First let $m$ grow at fixed $A$, then increase $A$. Check all claims on exact finite sums and verify the new Lean statements, imports and axioms.

## 5. Seek the missing upper bound

Attack the remaining harmonic bias by counting and Fourier approaches in parallel with the other coverage methods. Look for constraints from the actual positive-integer endpoints of the parity permutation. Record what depends on the rule at small states and identify arguments which preserve an undetermined density. The conjecture requires an unconditional proof of the upper comparison or an equivalent final step.
