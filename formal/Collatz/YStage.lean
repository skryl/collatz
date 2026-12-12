import Collatz.TritAggregate
import Collatz.YBudget
import Collatz.YShapeCount
import Collatz.PacedYTable

/-!
# Uniform translated descent after stopping both blocks
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function
open scoped Classical

theorem card_one {a : Shape} {k m G H L J u v : ℕ} (hm : 1000 ≤ m) (hk : 12100*m ≤ k)
    (hk' : k < 12100*(m+1)) {lo : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H L J u v k m G n) :
    (S.card:ℝ) ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^G * (9653738/10000000:ℝ)^k) := by
  obtain h | ⟨n,hn⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have ha := hS n hn
  have h₁ := ha.tall k (by omega)
  have h₂ := ha.tall (k+1000*m) le_rfl
  rw [ha.fits.t] at h₁
  rw [ha.fits.last] at h₂
  exact Trit.cost (by omega) (Nat.cast_nonneg _) (by positivity)
    (by linarith only [Trit.z_le]) h₁ h₂
    (ha.weighted rfl (by positivity) Trit.energy hm hk S hs hS)
    (budget (by omega) ha.gap ha.first ha.last)

theorem uniform : UniformRate := by
  obtain ⟨A,hA,ha⟩ := Trit.aggregate (9653738/10000000) (965374/1000000)
    (by norm_num) (by norm_num) 10
  refine ⟨2^14000000 + A, by positivity, ?_⟩
  intro k m G lo hk hk' hg
  by_cases hm : 1000 ≤ m
  · rw [add_mul, add_mul, add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    apply ha k G _ (records k m lo) (fun w =>
      Admissible w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 k m G)
      (records_card hk)
    · intro n hn
      obtain ⟨hv,ht⟩ := mem_filter.mp hn
      exact record_exists hm hk hg (mem_Ico.mp hv) ht
    · intro w _
      apply card_one (a := w.1) (H := w.2.1) (L := w.2.2.1) (J := w.2.2.2.1)
        (u := w.2.2.2.2.1) (v := w.2.2.2.2.2) (lo := lo) hm hk hk' _
      · exact fun _ hn => mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1
      · exact fun _ hn => (mem_filter.mp hn).2
  · apply (Trit.finite_period (by norm_num : (1:ℝ)/2 ≤ 965374/1000000)
      (G := G) (lo := lo) (k := k) (by omega) _).trans
    gcongr
    exact le_add_of_nonneg_right hA.le

theorem ordinary : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (Plan.Paced.stalled 64 B X).card * (B:ℝ)^(1271/25000:ℝ) ≤ K * X :=
  paced_ordinary uniform

theorem avoidance (r : ℝ) (hr : 965374/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (64*(X.log2+1)))).card:ℝ) ≤ K * X * r^R :=
  paced_avoidance uniform r hr

end Collatz.Barrier.Strong.Y
