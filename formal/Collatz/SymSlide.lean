import Collatz.SymAmplify

/-!
# Six discrepancy ranges for the charged slide

Use a different balance between the main and error terms in each range.
The numerical hypotheses on the two exponents are linear in the slide
scale and in the number of bits of the primitive difference.
-/

namespace Collatz.Barrier.Strong.Sym

set_option exponentiation.threshold 8192

private theorem range1 {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 0*m ≤ d) (hr : d ≤ 685*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 369 137 643 4077 108 230 23 1218
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range2 {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 685*m ≤ d) (hr : d ≤ 901*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 317 125 567 3595 138 169 22 1038
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range3 {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 901*m ≤ d) (hr : d ≤ 969*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 187 75 337 2137 89 95 21 610
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range4 {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 969*m ≤ d) (hr : d ≤ 990*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 355 143 641 4064 173 178 21 1158
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range5 {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 990*m ≤ d) (hr : d ≤ 996*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 253 102 457 2898 124 126 22 825
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range6 {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 996*m ≤ d) (hr : d ≤ 1000*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 213 86 385 2441 105 106 21 694
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

/-- Binary separation at the optimized height. -/
theorem charged_obstruction {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hr : d ≤ 1000*m)
    (ha : 5370*m+d ≤ a) (hc : 1074160*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) := by
  by_cases h0 : d ≤ 685*m
  · exact range1 hm (by omega) h0 ha hc hu hv hd
  by_cases h1 : d ≤ 901*m
  · exact range2 hm (by omega) h1 ha hc hu hv hd
  by_cases h2 : d ≤ 969*m
  · exact range3 hm (by omega) h2 ha hc hu hv hd
  by_cases h3 : d ≤ 990*m
  · exact range4 hm (by omega) h3 ha hc hu hv hd
  by_cases h4 : d ≤ 996*m
  · exact range5 hm (by omega) h4 ha hc hu hv hd
  exact range6 hm (by omega) hr ha hc hu hv hd

/-- The charged slide criterion, with the endpoint slack `G` separated
from the available terminal rank `K`. -/
theorem full_slide {m k U K G : ℕ} (s : ℕ → ℕ)
    (hm : 1000 ≤ m) (hk : K ≤ k+1000*m-U)
    (hC : 1274160*m+200*G ≤ 200*K)
    (hu : U ≤ 1000*m) (hu' : U+U ≤ k)
    (hlo : 2^(1000*m) ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(1000*m+1002*m))
    (hend : 2^K ≤ 3^(s (k-U))*2^G)
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall (1000*m) (k+1000*m-b) (s b) := by
  refine slide_charged ?_ s (by omega) (by omega) hk hu hu' hlo hhi hend hs
  intro d a c u v hd ha hc _ _ hu hv hne
  exact charged_obstruction hm (by omega) (by omega) (by omega) hu hv hne

end Collatz.Barrier.Strong.Sym
