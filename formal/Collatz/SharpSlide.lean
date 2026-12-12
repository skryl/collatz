import Collatz.BarrierSlide
import Collatz.SharpObstruction

/-!
# A separated block under two short-segment bounds

The first two blocks may have combined excess up to `78 * m`. Add this
to the cofactor budget, keeping the collision precision at `1000 * m`.
The asymmetric coefficient estimate allows both changes simultaneously.
-/

namespace Collatz.Barrier.Strong

/-- Find a full-length interior block with no small nonzero discrepancy. -/
theorem slide {k m : ℕ} (s : ℕ → ℕ) (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hlo : 2^(1000*m) ≤ 3^(s (1000*m)))
    (hhi : 3^(s (1000*m)) ≤ 2^(2078*m))
    (hend : 8700*m ≤ s (k-1000*m))
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, 1000*m ≤ b ∧ b+1000*m ≤ k ∧
      NoSmall (1000*m) (k+1000*m-b) (s b) := by
  refine slide_general (B := 1078*m) (A := 11*(1078*m)) (C := 7*(1078*m))
    (obstruction (by omega)) s (by omega) (by omega) (by omega)
    le_rfl (by omega) hlo ?_ (by omega) hs
  rwa [show 1000*m+1078*m = 2078*m by omega]

end Collatz.Barrier.Strong
