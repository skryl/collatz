import Collatz.YShape
import Collatz.BarrierSplitOuter

/-!
# Weighted count for one translated record with independently stopped blocks
-/

namespace Collatz.Barrier.Strong.Y

open Finset Shape

variable {a : Shape} {H L J u v k m G n : ℕ}

/-- The product of the two collision costs uses the actual split lengths.
The binary and ternary charges are kept separate for the rate estimate. -/
theorem AdmissibleAt.weighted_of_length {W : ℕ} {A C : ℝ} (ha : AdmissibleAt W a H L J u v k m G n)
    (hA : A = 1709000051/1000000000) (hC : 0 < C) (hM : TritEnergy A C)
    (hm : 1000 ≤ m) (hk : 1000*m ≤ k)
    {lo : ℕ} (S : Finset ℕ) (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, AdmissibleAt W a H L J u v k m G n) :
    ((S.card:ℝ) * A^(a.t+a.e))^4 ≤
      (40000*(1000*m:ℕ)*C)^2 * 2^(W+G) * (1001/1000:ℝ)^u *
        (101865/100000:ℝ)^(a.f+v) * (1+A)^(4*k+2*(1000*m)) *
          (A^a.e)^2 / 2^(2*(1000*m)) := by
  let P := 1000*m
  have hl := ha.fits.left
  have hb := ha.fits.right
  refine Split.outer hA hC hM P L J k (k+P-a.b) a.f a.s (a.t+a.e)
    (a.s-a.g) a.e (initialBound m a.f G W) (middleBound m u v) u v (W+G)
    (a.b-L) (k-(a.b+J)) a.t (by unfold P; omega) (by unfold P; omega) (by omega)
    ha.span le_rfl ha.cut ha.height le_rfl ha.le
    S (x L) (a.y J) (z k P) (a.v L) (a.w k J) (targetAt a k P L J H)
    ?_ (fun i hi => (hS i hi).local_mem) (fun i hi => (hS i hi).fits.count)
    (fun i hi => (hS i hi).fits.targetAt)
  exact inputs_inj_of_mod (fun i hi j hj => interval_inj (hs i hi) (hs j hj))
    (fun i hi => (hS i hi).fits)

theorem Admissible.weighted_of_length {A C : ℝ} (ha : Admissible a H L J u v k m G n)
    (hA : A = 1709000051/1000000000) (hC : 0 < C) (hM : TritEnergy A C)
    (hm : 1000 ≤ m) (hk : 1000*m ≤ k)
    {lo : ℕ} (S : Finset ℕ) (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H L J u v k m G n) :
    ((S.card:ℝ) * A^(a.t+a.e))^4 ≤
      (40000*(1000*m:ℕ)*C)^2 * 2^(11*m/5+G) * (1001/1000:ℝ)^u *
        (101865/100000:ℝ)^(a.f+v) * (1+A)^(4*k+2*(1000*m)) *
          (A^a.e)^2 / 2^(2*(1000*m)) :=
  AdmissibleAt.weighted_of_length ha hA hC hM hm hk S hs hS

theorem Admissible.weighted {A C : ℝ} (ha : Admissible a H L J u v k m G n)
    (hA : A = 1709000051/1000000000) (hC : 0 < C) (hM : TritEnergy A C)
    (hm : 1000 ≤ m) (hk : 12100*m ≤ k)
    {lo : ℕ} (S : Finset ℕ) (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H L J u v k m G n) :
    ((S.card:ℝ) * A^(a.t+a.e))^4 ≤
      (40000*(1000*m:ℕ)*C)^2 * 2^(11*m/5+G) * (1001/1000:ℝ)^u *
        (101865/100000:ℝ)^(a.f+v) * (1+A)^(4*k+2*(1000*m)) *
          (A^a.e)^2 / 2^(2*(1000*m)) := by
  exact ha.weighted_of_length hA hC hM hm (by omega) S hs hS

end Collatz.Barrier.Strong.Y
