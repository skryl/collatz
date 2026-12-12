import Collatz.AdditiveInteger
import Collatz.AdditiveMixed

/-!
# A computable integer comparison on three-term splits
-/

namespace Collatz.Additive

open Clock Finset

/-- Two positive starts hit one by the center. Their positive
remainder has no hit by the longer deadline. -/
def missedSplits (N : ℕ) : ℕ :=
  let u := centerStep (N+1)
  let v := hundredths 723 (N+1)
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
    if 0 < i ∧ 0 < j ∧ i+j < N ∧ Deadline.hit 1 u i = true ∧
      Deadline.hit 1 u j = true ∧ Deadline.hit 1 v (N-(i+j)) ≠ true then 1 else 0

theorem missedSplits_eq (N : ℕ) :
    let P := Deadline.By (rounded 1 1 0 (N+1)) 1
    missedSplits N = ways N P P (fun k => ¬Deadline.By (hundredths 723 (N+1)) 1 k) := by
  dsimp only [missedSplits,ways]
  rw [centerStep_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (N-(i+j)) (mem_range.mpr (by omega))]
  · split
    · rename_i h
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
      have ha := (Deadline.hit_iff _ _ _).mp h₄
      have hb := (Deadline.hit_iff _ _ _).mp h₅
      have hc := mt (Deadline.hit_iff _ _ _).mpr h₆
      split
      · rfl
      · rename_i h'
        exact (h' ⟨by omega,⟨h₁,ha⟩,⟨h₂,hb⟩,⟨by omega,hc⟩⟩).elim
    · rename_i h
      split
      · rename_i h'
        obtain ⟨_,⟨h₁,ha⟩,⟨h₂,hb⟩,⟨h₃,hc⟩⟩ := h'
        exact (h ⟨h₁,h₂,by omega,(Deadline.hit_iff _ _ _).mpr ha,
          (Deadline.hit_iff _ _ _).mpr hb,mt (Deadline.hit_iff _ _ _).mp hc⟩).elim
      · rfl
  · intro k _ hk
    split
    · omega
    · rfl

theorem test_eq (N : ℕ) :
    test N = 2*(missedSplits N : ℝ) / (((N:ℝ)+1)*(N+2)) := by
  rw [missedSplits_eq]
  unfold test mixed proportion
  rw [div_div_eq_mul_div, mul_comm]

private theorem compare (N d : ℕ) :
    (d:ℝ)*test N < 1 ↔ d*2*missedSplits N < (N+1)*(N+2) := by
  rw [test_eq,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_assoc]
  norm_cast

/-- This statement uses only natural numbers and finite tests on the left. -/
theorem integer_iff :
    (∀ d L : ℕ, ∃ N ≥ L, d*2*missedSplits N < (N+1)*(N+2)) ↔ Conjecture := by
  rw [← test_iff]
  constructor
  · intro hp ε he L
    obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
    have h₁ : 1 < (d:ℝ)*ε := (div_lt_iff₀ he).mp hd
    have hd' : (0:ℝ) < d := lt_trans (by positivity) hd
    obtain ⟨N,hn,h⟩ := hp d L
    exact ⟨N,hn,(lt_of_mul_lt_mul_left (((compare N d).mpr h).trans h₁) hd'.le).le⟩
  · intro hp d L
    obtain ⟨N,hn,h⟩ := hp (1/(d+1:ℝ)) (by positivity) L
    refine ⟨N,hn,(compare N d).mp ?_⟩
    calc
      _ ≤ d * (1/(d+1:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ < 1 := by rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]; linarith

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
example : missedSplits 29 = 1 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
/-- A 35-bit total for which a summand lands between the two
deadlines. These are single-orbit computations, with no sum enumeration. -/
theorem boundary_example :
    centerStep (17423073281+1) = 252 ∧ hundredths 723 (17423073281+1) = 253 ∧
    Deadline.hit 1 252 243204096 = false ∧ Deadline.hit 1 253 243204096 = true ∧
    Deadline.hit 1 253 486408192 = false ∧ Deadline.hit 1 254 486408192 = true := by
  decide +kernel

end Collatz.Additive
