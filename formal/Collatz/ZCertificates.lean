import Collatz.ZAmplify

/-!
# Seven discrepancy ranges for the charged slide

Use a different balance between the main and error terms in each range.
The numerical hypotheses on the two exponents are linear in the slide
scale and in the number of bits of the primitive difference.
-/

namespace Collatz.Barrier.Strong.Z

set_option exponentiation.threshold 8192

private theorem range1 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 0*m ≤ d) (hr : d ≤ 588*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 572 217 197 375 355 2251 75 150 217 11 8 22
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range2 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 588*m ≤ d) (hr : d ≤ 828*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 372 139 126 246 233 1478 66 85 139 11 8 21
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range3 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 828*m ≤ d) (hr : d ≤ 929*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 788 293 265 523 495 3139 154 171 293 11 8 21
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range4 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 929*m ≤ d) (hr : d ≤ 974*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 817 303 274 543 514 3259 166 173 303 11 8 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range5 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 974*m ≤ d) (hr : d ≤ 991*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 764 283 256 508 481 3050 157 160 283 11 8 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range6 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 991*m ≤ d) (hr : d ≤ 997*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 818 303 274 544 515 3266 169 171 303 11 8 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range7 (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hl : 997*m ≤ d) (hr : d ≤ 1000*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify hG 716 265 240 476 451 2860 148 149 265 11 8 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by intros; omega)
    hu hv hd

/-- Binary separation at the optimized height. -/
theorem charged_obstruction (hG : Amplification) {m d a c u v : ℕ}
    (hm : 1000 ≤ m) (hr : d ≤ 1000*m)
    (ha : 6320*m+d ≤ a) (hc : 1249560*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) := by
  by_cases h0 : d ≤ 588*m
  · exact range1 hG hm (by omega) h0 ha hc hu hv hd
  by_cases h1 : d ≤ 828*m
  · exact range2 hG hm (by omega) h1 ha hc hu hv hd
  by_cases h2 : d ≤ 929*m
  · exact range3 hG hm (by omega) h2 ha hc hu hv hd
  by_cases h3 : d ≤ 974*m
  · exact range4 hG hm (by omega) h3 ha hc hu hv hd
  by_cases h4 : d ≤ 991*m
  · exact range5 hG hm (by omega) h4 ha hc hu hv hd
  by_cases h5 : d ≤ 997*m
  · exact range6 hG hm (by omega) h5 ha hc hu hv hd
  exact range7 hG hm (by omega) hr ha hc hu hv hd

/-- The charged slide criterion, with the endpoint slack `G` separated
from the available terminal rank `K`. -/
theorem slide (hG : Amplification) {m k U K G : ℕ} (s : ℕ → ℕ)
    (hm : 1000 ≤ m) (hk : K ≤ k+1000*m-U)
    (hA : 7320*m ≤ K) (hC : 1449560*m+200*G ≤ 200*K)
    (hu : U ≤ 1000*m) (hu' : U+U ≤ k)
    (hlo : 2^(1000*m) ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(1000*m+1002*m))
    (hend : 2^K ≤ 3^(s (k-U))*2^G)
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall (1000*m) (k+1000*m-b) (s b) := by
  refine slide_charged ?_ s (by omega) (by omega) hk hu hu' hlo hhi hend hs
  intro d a c u v hd ha hc _ _ hu hv hne
  exact charged_obstruction hG hm (by omega) (by omega) (by omega) hu hv hne

end Collatz.Barrier.Strong.Z
