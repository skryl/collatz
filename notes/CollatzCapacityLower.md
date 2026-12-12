# A lower bound for simultaneous Collatz synchronization

Let \(T\) be the shortcut Collatz map. Start \(D\) consecutive trajectories at \(x,\ldots,x+D-1\) with \(x\) uniform in the 2-adic integers. Let \(T_D\) be the first common time when both their values and their accumulated odd-step counts agree. Put \(a=\lfloor\log_2 D\rfloor\). The fixed-family coefficient \(\kappa_D=\lim_{t\to\infty}\sqrt t\,\Pr(T_D>t)\) satisfies
\[
\frac{\sqrt\pi}{2}\kappa_D\ \ge\begin{cases}
 a+1/8 & D\ge2,\\
 a+8458903/4194304 & D\ge32 .
\end{cases}
\]
The second additive term is about 2.01676. The starting point is the earlier lower bound \(a\), obtained using all parity words of length \(a\). [Synchronization of growing Collatz blocks, lower comparison](https://rstation.ai/problems/collatz/papers/124)

## Finite-time odd counts

Write \(S_t(n)\) for the number of odd inputs in the first \(t\) shortcut steps. Let \(U_t\) and \(V_t\) be its maximum and minimum over the block. Leen’s Theorem 5.1 gives \((\sqrt\pi/2)\kappa_D=\mathbb E\sum_{v\ge0} b_v\), where \(b_v\ge0\) is the conditional drift of \(U_v-V_v\), zero after fusion. Hence \((\sqrt\pi/2)\kappa_D\ge\mathbb E(U_t-V_t)\) at every finite time. Moreover \(\mathbb E U_t-t/2\) and \(t/2-\mathbb E V_t\) are each nondecreasing. Conditional on the first \(t\) source bits, each individual trajectory has a fair next parity, including a representative chosen from either extreme by a rule using those bits. The maximum dominates that representative on the next step, and the minimum is bounded above by its selected representative. Thus bounds for the two centered extremes at different times can be added by passing to the later time. [Leen, *Late synchronization and the geometry of Collatz families*, Theorem 5.1](https://doi.org/10.5281/zenodo.23268753)

It suffices to use a subblock of length \(2^a\). The odd-count range at time \(a\) is exactly \(a\). Select the all-even member \(L=2^a m\) and the all-odd member. Their expected count difference at time \(a+2\) is still \(a\), since each has two further fair marginal parities conditional on its selection.

With probability \(1/2\), the position of \(L\) lies in the upper half of the subblock, so \(L-2^{a-1}\) is also available. This competitor takes \(a-1\) even steps and one odd step to \(3m-1\). Independently of the position, \(m\equiv3\pmod4\) has probability \(1/4\), since the tail bits of the Haar root are uniform. On this event \(L\) takes two further odd steps while the competitor takes two even steps. The minimum falls at least one below the selected all-even member's count. Using the selected high member as a lower bound on the maximum proves the \(1/8\) gain.

## A finite calculation for \(D\ge32\)

Fix \(b=5\). In the subblock take the 32 members divisible by \(2^{a-b}\). After \(a-b\) even steps they form a consecutive block with Haar-uniform first member. Indeed, conditional on the position of the first such member, division by \(2^{a-b}\) retains a fresh Haar quotient, up to a fixed integer translation. At horizon \(a-b+24\) the expected minimum is therefore at most
\[
 L=2^{-24}\sum_{i\bmod 2^{24}}\min_{0\le j<32}S_{24}(i+j)
 =137770404/2^{24}.
\]

For the maximum take the 32 members congruent to \(-1\bmod 2^{a-b}\). They can be written \(2^{a-b}m-1\) for 32 consecutive quotients. Each takes \(a-b\) odd steps, ending at \(3^{a-b}m-1\). The first endpoint is Haar-uniform because multiplication by an odd number preserves Haar measure. Therefore at horizon \(a-b+14\) the expected maximum is at least \(a-b+H\), where
\[
 H=\min_{g\in\langle3\rangle\bmod 2^{14}}
 2^{-14}\sum_{i\bmod 2^{14}}\max_{0\le j<32}S_{14}(i+gj)
 =167584/2^{14}.
\]
The two subsets need not be independent. Transferring the centered high estimate forward ten steps adds \(10/2=5=b\) to its uncentered value. At the later horizon the expected range is at least \(a+H-L\), giving the stated fraction.

The finite sums use the exact recursion \(S_{t+1}(2j)=S_t(j)\) and \(S_{t+1}(2j+1)=1+S_t(3j+2)\). At depth \(t\) all values depend only on the residue modulo \(2^t\). The verifier checks all 4,096 powers of three modulo \(2^{14}\), with the minimum first attained at stride 6,675. The computation concerns odd counts on Haar cylinders. It needs no trajectory termination assumption. [Exact C++ verifier](../checks/verify_capacity_lower.cpp)

From the repository root, reproduce the finite sums with

```sh
c++ -std=c++17 -O2 checks/verify_capacity_lower.cpp -o /tmp/verify-capacity
/tmp/verify-capacity
```
