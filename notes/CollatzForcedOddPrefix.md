# An extra forced odd step in every run of length at least three

Let \(T(n)=n/2\) for even \(n\) and \(T(n)=(3n+1)/2\) for odd \(n\). Count an odd step when its **input** is odd. Write \(a=\lfloor\log_2 d\rfloor\) for a run of \(d\) consecutive positive integers. For \(a\ge2\), put
\[
 L=\lceil\log_2(3^a)\rceil+2,\qquad B=a+L.
\]
At least one member has **at least \(a+1\) odd inputs among its first \(B\) shortcut steps**. This statement iterates the shortcut map through a fixed horizon. Its application to first-hit times below ensures the horizon ends before the first visit to 1.

## A proof with integer congruences

Use the first \(2^a\) members, which contain a unique \(H=2^a m-1\). Its first \(a\) inputs are odd. Indeed \(T(2u-1)=3u-1\), and induction gives \(V=T^a(H)=3^a m-1\). If \(2^L\nmid V\), fewer than \(L\) halvings expose an odd input at \(V\). Processing that input uses at most \(L\) more steps.

Otherwise choose the companion \(C=H+\epsilon2^{a-1}\), for the sign \(\epsilon\in\{-1,1\}\) that keeps it in the same \(2^a\)-member block. Its first \(a-1\) inputs are odd, since \(C+1=2^{a-1}(2m+\epsilon)\). Put \(Y=T^{a-1}(C)\). The same induction gives
\[
  3Y=2V+b,\qquad b=\epsilon3^a-1,
  \qquad 3Y\equiv b\pmod{2^{L+1}} .
\]
Write \(u=v_2(b)\), taking valuations of absolute values. The odd integer \(w=b/2^u\) is different from \(-1\). For the plus sign it is positive. For the minus sign, \(3^a+1\) is congruent to 2 or 4 modulo 8 and exceeds 4 for \(a\ge2\), so it cannot be a power of two. Put \(v=v_2(w+1)\ge1\). We have
\[
 2^{u+v}\le |b+2^u|\le 2(3^a+1)<4\cdot3^a,
 \qquad u+v+1\le L .
\]
Thus \(Y\) has exactly \(u\) initial halvings. Its next input \(Y/2^u\) is odd. Moreover \(3Y/2^u+1\equiv w+1\bmod 2^{L+1-u}\), so the output \((3Y/2^u+1)/2\) of that odd step has valuation exactly \(v-1\). After another \(v-1\) halvings the next input is odd. Both odd steps have been processed within \(u+v+1\le L\) steps from \(Y\). This gives at least \(a+1\) odds within \((a-1)+L\le B\) steps of the companion.

For \(d=3\) the same extra step holds with \(B=3\). The odd counts after three steps for residues \(0,1,\ldots,7\) are \(0,2,1,2,1,1,2,3\), and every cyclic triple contains a count at least two. For \(d=2\) the extra step is impossible. For every even \(N\ge6\), the consecutive integers \((2^N-4)/3\) and \((2^N-1)/3\) each have exactly one odd step before their first visit to 1. Both ordinary first-hit times are \(N+1\). For the first integer two initial halvings give \((2^{N-2}-1)/3\).

As a check, direct finite enumeration for \(a=2,3,4,5\) gives respective minimum block maxima of \(3,5,6,8\) odd inputs at the specified horizons \(B=8,10,13,15\). Compute the \(B\)-step count for arbitrary starting residues modulo \(2^B\), then take the maximum on every cyclic interval of length \(2^a\) and the minimum of those maxima. Two inputs congruent modulo \(2^B\) have identical first \(B\) parities, including for windows crossing the period boundary.

## Counting runs close to the fastest possible clock

Consider pairwise disjoint \(d\)-runs with every member at least \(X>2^B\) and with common ordinary first-hit time \(h\le\log_2X+K\). The bound also applies separately at each clock if different runs have different clocks. For the distinguished member \(z\) above, no shortcut iterate through time \(B\) reaches 1, since \(T^j(z)\ge z/2^j>1\). Let \(s\) be its total number of odd inputs before the first hit. Unrolling the ordinary orbit gives
\[
 2^h=z\,6^s\prod_{v\text{ odd input}}\Big(1+\frac{1}{3v}\Big).
\]
Here \(s\ge a+1\). Hence \(s<K/\log_2 6\), or \(s\le J=\lceil K/\log_2 6\rceil-1\). No such run exists if \(J<a+1\).

At fixed \(h\) and \(s\), there are \(h-s\) shortcut steps. If the first \(B\) steps contain \(e\ge a+1\) odd inputs, the suffix contains \(s-e\) odd inputs. The terminal value 1 and a complete parity word determine at most one start, by reversing its affine steps. Thus an explicit bound on the number of disjoint runs at that clock is
\[
 \sum_{s=a+1}^{J}\ \sum_{e=a+1}^{\min(B,s)}
  {B\choose e}{h-s-B\choose s-e},
\]
with infeasible lengths contributing zero. Distinct disjoint runs use distinct distinguished members. For overlapping run anchors, the count is at most \(d\) times this bound. In particular for fixed \(d,K\) with \(J\ge a+1\), the number is \(O_{d,K}((\log X)^{J-a-1})\). Summing over possible clocks adds only a factor depending on \(K\), since \(\log_2X\le h\le\log_2X+K\). This saves one further power beyond using the all-odd representative alone. The statement complements the existence bounds for fast runs. [Fast-run lower bounds](CollatzRoutedFastRuns.md)
