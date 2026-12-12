import Collatz.ZCertificates
import Collatz.ZPadeGCD

/-!
# Slide with the common divisor supplied

At rank `K ≥ 7320m` the available terminal budget `G` can include
`11m/5` plus up to `70m` extra bits of loss.
-/

namespace Collatz.Barrier.Strong.Z

/-- No small nonzero difference at some cut, for a variable left
endpoint represented by translating the cut index. -/
theorem full_slide {m k U K G : ℕ} (s : ℕ → ℕ)
    (hm : 1000 ≤ m) (hk : K ≤ k+1000*m-U)
    (hA : 7320*m ≤ K) (hC : 1449560*m+200*G ≤ 200*K)
    (hu : U ≤ 1000*m) (hu' : U+U ≤ k)
    (hlo : 2^(1000*m) ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(1000*m+1002*m))
    (hend : 2^K ≤ 3^(s (k-U))*2^G)
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall (1000*m) (k+1000*m-b) (s b) := by
  exact slide Pade.large_divisor_general s hm hk hA hC hu hu' hlo hhi hend hs

end Collatz.Barrier.Strong.Z
