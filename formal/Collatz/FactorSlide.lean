import Collatz.FactorAmplify
import Collatz.EulerRows

/-!
# Four discrepancy ranges for the charged slide

Use a different balance between the main and error terms in each range.
The numerical hypotheses on the two exponents are linear in the slide
scale and in the number of bits of the primitive difference.
-/

namespace Collatz.Barrier.Strong.Factor

set_option exponentiation.threshold 262144
set_option maxHeartbeats 1000000

private theorem range1 {m d a c u v : ℕ} (row1 : LargeFactor 12600 4725 1 2718 20808 74)
    (hm : 10000000 ≤ m) (hl : 0*m ≤ d) (hr : d ≤ 500*m)
    (ha : 4000*m+d ≤ a) (hc : 800000*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 100000000 2700000000 12600 4725 7875 49927 278 3674 25 1 2718 20808 74
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    row1 (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range2 {m d a c u v : ℕ} (row2 : LargeFactor 43680 15899 1 10013 80788 172)
    (hm : 10000000 ≤ m) (hl : 500*m ≤ d) (hr : d ≤ 815*m)
    (ha : 4000*m+d ≤ a) (hc : 800000*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 100000000 2700000000 43680 15899 27781 176128 4897 9764 22 1 10013 80788 172
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    row2 (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range3 {m d a c u v : ℕ} (row3 : LargeFactor 55440 19847 1 13068 111996 156)
    (hm : 10000000 ≤ m) (hl : 815*m ≤ d) (hr : d ≤ 967*m)
    (ha : 4000*m+d ≤ a) (hc : 800000*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 100000000 2700000000 55440 19847 35593 225655 8936 10421 21 1 13068 111996 156
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    row3 (by omega) (by omega) (by intros; omega)
    hu hv hd

private theorem range4 {m d a c u v : ℕ} (row4 : LargeFactor 55440 19737 1 13066 106360 164)
    (hm : 10000000 ≤ m) (hl : 967*m ≤ d) (hr : d ≤ 1000*m)
    (ha : 4000*m+d ≤ a) (hc : 800000*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) :=
  amplify 100000000 2700000000 55440 19737 35703 226352 9835 9777 21 1 13066 106360 164
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    row4 (by omega) (by omega) (by intros; omega)
    hu hv hd

/-- Binary separation at the optimized height. -/
theorem charged_obstruction {m d a c u v : ℕ}
    (hm : 10000000 ≤ m) (hr : d ≤ 1000*m)
    (ha : 4000*m+d ≤ a) (hc : 800000*m+200*d ≤ 317*c)
    (hu : u ≤ 2^(1002*m+10)) (hv : v ≤ 2^(1002*m+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(d+1) < Nat.dist (2^a*u) (3^c*v) := by
  by_cases h0 : d ≤ 500*m
  · exact range1 Euler.row1 hm (by omega) h0 ha hc hu hv hd
  by_cases h1 : d ≤ 815*m
  · exact range2 Euler.row2 hm (by omega) h1 ha hc hu hv hd
  by_cases h2 : d ≤ 967*m
  · exact range3 Euler.row3 hm (by omega) h2 ha hc hu hv hd
  exact range4 Euler.row4 hm (by omega) hr ha hc hu hv hd

/-- The charged slide criterion, with the endpoint slack `G` separated
from the available terminal rank `K`. -/
theorem full_slide {m k U K G : ℕ} (s : ℕ → ℕ)
    (hm : 10000000 ≤ m) (hk : K ≤ k+1000*m-U)
    (hC : 1000000*m+200*G ≤ 200*K)
    (hu : U ≤ 1000*m) (hu' : U+U ≤ k)
    (hlo : 2^(1000*m) ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(1000*m+1002*m))
    (hend : 2^K ≤ 3^(s (k-U))*2^G)
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall (1000*m) (k+1000*m-b) (s b) := by
  refine slide_charged ?_ s (by omega) (by omega) hk hu hu' hlo hhi hend hs
  intro d a c u v hd ha hc _ _ hu hv hne
  exact charged_obstruction hm (by omega) (by omega) (by omega) hu hv hne

end Collatz.Barrier.Strong.Factor
