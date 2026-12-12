import Collatz.TritAggregate
import Collatz.XRegularRate
import Collatz.XAtypical
import Collatz.PacedTable

/-!
# Uniform translated estimates with two blocks of equal length
-/

namespace Collatz.Barrier.Strong.X

open Finset Function
open scoped Classical


theorem uniform : UniformRate := by
  obtain ⟨A,hA,ha⟩ := Trit.aggregate (965499/1000000) (9655/10000)
    (by norm_num) (by norm_num) 8
  obtain ⟨B,hB,hb⟩ := atypical
  refine ⟨2^14000000 + A + B, by positivity, ?_⟩
  intro k m G lo hk hk' hg
  by_cases hm : 1000 ≤ m
  · let F := (Ico lo (lo+2^k)).filter (Tall k m G)
    let S := F.filter (Regular k m)
    let T := F.filter fun n => ¬ Regular k m n
    have hs : (S.card:ℝ) ≤ A * 2^k * 2^G * (9655/10000:ℝ)^k := by
      apply ha k G S (records k m lo) (fun w =>
        Admissible w.1 w.2.1 w.2.2.1 w.2.2.2 k m G) (records_card hk)
      · intro n hn
        obtain ⟨hf,hr⟩ := mem_filter.mp hn
        obtain ⟨hv,ht⟩ := mem_filter.mp hf
        exact record_exists hm hk hg (mem_Ico.mp hv) ht hr
      · intro w _
        apply card_one (a := w.1) (H := w.2.1) (u := w.2.2.1)
          (v := w.2.2.2) (lo := lo) hm hk hk' _
        · exact fun _ hn => mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        · exact fun _ hn => (mem_filter.mp hn).2
    have ht := hb k m G hk hk' hg lo T (by
      intro n hn
      obtain ⟨hf,hr⟩ := mem_filter.mp hn
      obtain ⟨hv,ht⟩ := mem_filter.mp hf
      exact ⟨(mem_Ico.mp hv).1,(mem_Ico.mp hv).2,ht k (by omega),hr⟩)
    have he : F.card = S.card + T.card :=
      (card_filter_add_card_filter_not (Regular k m)).symm
    rw [he, Nat.cast_add]
    apply (add_le_add hs ht).trans
    rw [← add_mul, ← add_mul, ← add_mul]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · apply (Trit.finite_period (by norm_num : (1:ℝ)/2 ≤ 9655/10000)
      (G := G) (lo := lo) (k := k) (by omega) _).trans
    gcongr
    exact (le_add_of_nonneg_right hA.le).trans (le_add_of_nonneg_right hB.le)

theorem ordinary : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (Plan.Paced.stalled 64 B X).card * (B:ℝ)^(1013/20000:ℝ) ≤ K * X :=
  paced_ordinary uniform

theorem avoidance (r : ℝ) (hr : 9655/10000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (64*(X.log2+1)))).card:ℝ) ≤ K * X * r^R :=
  paced_avoidance uniform r hr

end Collatz.Barrier.Strong.X
