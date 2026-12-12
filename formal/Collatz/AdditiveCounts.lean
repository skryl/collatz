import Collatz.AdditiveTriple
import Collatz.MeanApplication

/-!
# Representations of one integer by three positive starts
-/

namespace Collatz.Additive

open Finset Mean
open scoped Classical

/-- Ordered positive triples of prescribed types with the given sum. -/
noncomputable def ways (N : ℕ) (P Q R : ℕ → Prop) : ℕ :=
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
    if i+j+k=N ∧ (0 < i ∧ P i) ∧ (0 < j ∧ Q j) ∧ (0 < k ∧ R k) then 1 else 0

theorem ways_pos (N : ℕ) (P Q R : ℕ → Prop) :
    0 < ways N P Q R ↔
      ∃ i j k, i+j+k=N ∧ (0 < i ∧ P i) ∧ (0 < j ∧ Q j) ∧ (0 < k ∧ R k) := by
  unfold ways
  simp only [Nat.pos_iff_ne_zero, ne_eq, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_range,ite_eq_right_iff,one_ne_zero,imp_false]
  push Not
  constructor
  · rintro ⟨i,_,j,_,k,_,h⟩
    exact ⟨i,j,k,h⟩
  · rintro ⟨i,j,k,h⟩
    exact ⟨i,by omega,j,by omega,k,by omega,h⟩

theorem ways_eq (N : ℕ) (P Q R : ℕ → Prop) :
    (ways N P Q R : ℂ) =
      triple (N+1) N (fun n => flag P n) (fun n => flag Q n) (fun n => flag R n) := by
  unfold ways triple
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases he : i+j+k=N
  · by_cases h₁ : 0 < i ∧ P i <;> by_cases h₂ : 0 < j ∧ Q j <;>
      by_cases h₃ : 0 < k ∧ R k <;> simp only [flag,he,h₁,h₂,h₃] <;> norm_num
  · simp [he]

private theorem row (N i : ℕ) (hi : i < N+1) :
    (∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
        if i+j+k=N then (1:ℂ) else 0) = (N:ℂ)+1-i := by
  have h (j : ℕ) : (∑ k ∈ range (N+1), if i+j+k=N then (1:ℂ) else 0) =
      if j < N+1-i then 1 else 0 := by
    apply Eq.trans (sum_boole _ _)
    split
    · have he : {k ∈ range (N+1) | i+j+k=N} = {N-(i+j)} := by
        ext k
        simp only [mem_filter,mem_range,mem_singleton]
        omega
      rw [he,card_singleton,Nat.cast_one]
    · have he : {k ∈ range (N+1) | i+j+k=N} = ∅ := by
        ext k
        simp only [mem_filter,mem_range,notMem_empty,iff_false]
        omega
      rw [he,card_empty,Nat.cast_zero]
  have ht : {j ∈ range (N+1) | j < N+1-i} = range (N+1-i) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  simp_rw [h]
  rw [sum_boole,ht,card_range,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]

/-- All nonnegative triples with sum N before deleting the zero coordinates. -/
theorem volume (N : ℕ) :
    triple (N+1) N 1 1 1 = ((N:ℂ)+1)*(N+2)/2 := by
  have hs : (∑ i ∈ range (N+1), (i:ℂ)) * 2 = ((N:ℂ)+1)*N := by
    have h := sum_range_id_mul_two (N+1)
    rw [Nat.add_sub_cancel] at h
    rw [← Nat.cast_sum]
    exact_mod_cast h
  simp only [triple,Pi.one_apply,mul_one]
  rw [sum_congr rfl (fun i hi => row N i (mem_range.mp hi)), sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linear_combination -hs/2

end Collatz.Additive
