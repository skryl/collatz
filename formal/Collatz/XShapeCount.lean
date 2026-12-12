import Collatz.XShape
import Collatz.BarrierSplitOuter

/-!
# Weighted bound for one translated record
-/

namespace Collatz.Barrier.Strong.X

open Finset Shape

variable {a : Shape} {H u v k m G n : ℕ}

/-- A nonempty family with a common record satisfies the three-block bound.
Only the sum of the two ternary lengths is needed for the price of the
trit estimates. -/
theorem Admissible.weighted {A C : ℝ} (ha : Admissible a H u v k m G n)
    (hA : A = 1709000051/1000000000) (hC : 0 < C) (hM : TritEnergy A C)
    (hm : 1000 ≤ m) (_hk : 14000*m ≤ k)
    {lo : ℕ} (S : Finset ℕ) (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H u v k m G n) :
    ((S.card:ℝ) * A^(a.t+a.e))^4 ≤
      (40000*(1000*m:ℕ)*C)^2 * 2^(11*m/5+G) * (1001/1000:ℝ)^u *
        (103026/100000:ℝ)^(a.f+v) * (1+A)^(4*k+2*(1000*m)) *
          (A^a.e)^2 / 2^(2*(1000*m)) := by
  let P := 1000*m
  have h₁ := ha.tall (1000*m) (by omega)
  rw [ha.fits.f] at h₁
  have hl := ha.fits.left
  have hb := ha.fits.right
  refine Split.outer hA hC hM P P P k (k+P-a.b) a.f a.s (a.t+a.e)
    (a.s-a.g) a.e (initialBound m a.f G) (middleBound m u v) u v (11*m/5+G)
    (a.b-P) (k-(a.b+P)) a.t (by unfold P; omega) (by unfold P; omega)
    (by omega) h₁ le_rfl ha.cut ha.height le_rfl ha.le
    S (x P) (a.y P) (z k P) (a.v P) (a.w k P) (a.targetAt k P P H)
    ?_ (fun i hi => (hS i hi).local_mem) (fun i hi => (hS i hi).fits.count)
    (fun i hi => (hS i hi).fits.targetAt)
  exact inputs_inj_of_mod (fun i hi j hj => interval_inj (hs i hi) (hs j hj))
    (fun i hi => (hS i hi).fits)

end Collatz.Barrier.Strong.X
