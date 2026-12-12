import Collatz.PhasePredMerge

/-!
# A finite list of guesses against a geometric shift

For a finite list A and baseline j the weight is the probability that
j plus an independent geometric variable lands in A. It never exceeds
the probability carried by a consecutive list starting at j.
-/

namespace Collatz.Phase

open Finset Function

noncomputable def listCap (m : ℕ) : ℝ := 1 - (1/3 : ℝ)^m

theorem listCap_mem (m : ℕ) : listCap m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    sub_le_self _ (by positivity)⟩

theorem listCap_succ (m : ℕ) : listCap (m+1) = (2+listCap m)/3 := by
  rw [listCap,listCap,pow_succ]
  ring

private noncomputable def digitPrice (j r : ℕ) : ℝ :=
  if j ≤ r then (2/3)*(1/3 : ℝ)^(r-j) else 0

noncomputable def listWeight (A : Finset ℕ) (j : ℕ) : ℝ := ∑ r ∈ A, digitPrice j r

theorem listWeight_nonneg (A : Finset ℕ) (j : ℕ) : 0 ≤ listWeight A j := by
  refine sum_nonneg (fun _ _ => ?_)
  unfold digitPrice
  split <;> positivity

theorem listWeight_step (A : Finset ℕ) (j : ℕ) :
    3*listWeight A j = 2*(if j ∈ A then 1 else 0) + listWeight A (j+1) := by
  have he (r : ℕ) : 3*digitPrice j r = (if j=r then 2 else 0) + digitPrice (j+1) r := by
    rcases lt_trichotomy j r with h|h|h
    · unfold digitPrice
      rw [ite_eq_right h.ne,ite_eq_left h.le,ite_eq_left (by omega : j+1 ≤ r),
        show r-j = (r-(j+1))+1 by omega,pow_succ]
      ring
    · subst r
      norm_num [digitPrice]
    simp [digitPrice, h.ne', h.not_ge, (show ¬j+1 ≤ r by omega)]
  simp only [listWeight,mul_sum,he,sum_add_distrib,sum_ite_eq]
  split <;> simp

theorem listWeight_le {m : ℕ} {A : Finset ℕ} (hA : A.card ≤ m) (j : ℕ) :
    listWeight A j ≤ listCap m := by
  induction m generalizing A j with
  | zero =>
    have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    simp [hz,listWeight,listCap]
  | succ m ih =>
    by_cases h : A.Nonempty
    · let r := A.min' h
      have hr : r ∈ A := min'_mem _ _
      have he : (A.erase r).card ≤ m := by
        rw [card_erase_of_mem hr]
        omega
      rw [listWeight,← add_sum_erase _ _ hr,listCap_succ]
      rcases le_or_gt j r with hj|hj
      · have hu : digitPrice j r ≤ 2/3 := by
          rw [digitPrice,ite_eq_left hj]
          exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        have hs : (∑ i ∈ A.erase r, digitPrice j i) ≤ listWeight (A.erase r) (r+1)/3 := by
          rw [listWeight,sum_div]
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hne,hin⟩ := mem_erase.mp hi
          have hi' : r < i := lt_of_le_of_ne (min'_le _ _ hin) hne.symm
          rw [digitPrice,digitPrice,ite_eq_left (hj.trans hi'.le),
            ite_eq_left (show r+1 ≤ i from hi')]
          have ht : i-(r+1)+1 ≤ i-j := by omega
          have hw := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) ht
          rw [pow_succ] at hw
          linarith only [hw]
        linarith only [hu,hs,ih he (r+1)]
      rw [digitPrice,ite_eq_right hj.not_ge,zero_add]
      change listWeight (A.erase r) j ≤ _
      linarith only [ih he j,(listCap_mem m).2]
    rw [not_nonempty_iff_eq_empty.mp h]
    simpa only [listWeight,sum_empty] using (listCap_mem (m+1)).1

end Collatz.Phase
