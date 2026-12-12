import Collatz.PhaseFamily
import Collatz.PhaseSparse

/-!
# Sampling a residue class for a periodic pair of clocks

The same exceptional residues control all labels, all indices and
all rows of a fixed stride. A sampled row may also be changed at B entries.
-/

namespace Collatz.Phase

open Finset Passage
open scoped Classical

private theorem row_error (B t r N : ℕ) (hr : 0 < r) (hN : 0 < N)
    (f g E : ℕ → ℝ) (hE : ∀ n, E n ∈ Set.Icc (0:ℝ) 1)
    (S : Finset ℕ) (hS : S.card ≤ B)
    (h0 : ∀ n, n ∉ S → BalancedMerger t r n → E n = 0)
    (h : ∀ i < r, ∀ n, |f (i+r*n) - g n| ≤ E (r*n)) :
    |avg (r*N) f - avg N g| ≤
      (B + 2^t : ℝ) / N + r * (1 - (count (BalancedMerger t r) (2^t) : ℝ) / 2^t) := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ : (∑ n ∈ range N, E (r*n)) ≤ ∑ i ∈ range (r*N), E i := by
    rw [Digit.split_sum]
    simpa only [zero_add] using
      single_le_sum (f := fun i => ∑ n ∈ range N, E (i+r*n))
        (fun i _ => sum_nonneg fun n _ => (hE _).1) (mem_range.mpr hr)
  have h₂ : |(∑ i ∈ range (r*N), f i) - r * ∑ n ∈ range N, g n| ≤
      r * ∑ i ∈ range (r*N), E i := by
    rw [Digit.split_sum, ← card_range r, ← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul,
      ← sum_const, card_range, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun n _ => h i (mem_range.mp hi) n).trans h₁)
  let H : ℕ → ℝ := fun n => if n ∈ S then 0 else E n
  have hh (n : ℕ) : H n ∈ Set.Icc (0:ℝ) 1 := by
    unfold H
    split
    · simp
    · exact hE n
  have hm (n : ℕ) (_ : 0*2^t ≤ n) (hm : BalancedMerger t r n) : H n = 0 := by
    unfold H
    split
    · rfl
    · exact h0 n (by assumption) hm
  have he : (∑ n ∈ range (r*N), E n) ≤ (B:ℝ) + ∑ n ∈ range (r*N), H n := by
    have ha : (∑ n ∈ range (r*N), if n ∈ S then (1:ℝ) else 0) ≤ B := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr ((card_le_card (fun n hn => (mem_filter.mp hn).2)).trans hS)
    refine le_trans ?_ (add_le_add ha (le_refl _))
    rw [← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    by_cases hx : n ∈ S
    · simpa [H,hx] using (hE n).2
    · simp [H,hx]
  have h₃ := Mean.sum_merger_error 0 t r (r*N) H hh hm
  rw [Nat.cast_mul,Nat.cast_zero,zero_add,one_mul] at h₃
  rw [avg, avg, Nat.cast_mul, ← mul_div_mul_left (∑ i ∈ range N, g i) (N:ℝ) hp.ne',
    ← sub_div, abs_div, abs_of_pos (mul_pos hp hn), div_le_iff₀ (mul_pos hp hn)]
  refine h₂.trans ((mul_le_mul_of_nonneg_left (he.trans (add_le_add (le_refl _) h₃)) hp.le).trans_eq ?_)
  field_simp
  ring

theorem row_flat (B d e a b r : ℕ) (hr : 0 < r) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F, Family B d e a b F → ∀ u z j k q, q < r →
      ∀ g, (∀ n, g n ∈ Set.Icc (0:ℝ) 1) → (∃ S : Finset ℕ, S.card ≤ B ∧ ∀ n ∉ S, g n = F u z j k (r*n+q)) →
      |avg (r*N) (F u z j k) - avg N g| ≤ ε := by
  obtain ⟨C,hC,hC'⟩ := balancedMerger_tail
  obtain ⟨m,hm⟩ := exists_nat_gt (2*r*(C*(1+(r.log2:ℝ)))/ε)
  have hmp : (0:ℝ) < m := lt_trans (by positivity) hm
  let t := m^2
  let L := r*(3^t*B)+B
  have hsm : Real.sqrt t = (m:ℝ) := by
    unfold t
    rw [Nat.cast_pow, Real.sqrt_sq hmp.le]
  have ht : r * (1 - (count (BalancedMerger t r) (2^t) : ℝ)/2^t) ≤ ε/2 := by
    have hh := hC' t r
    rw [hsm] at hh
    apply le_of_mul_le_mul_left _ hmp
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) r),
      (div_lt_iff₀ he).mp hm]
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (2*(L + 2^t : ℝ)/ε)
  refine ⟨N₀,?_⟩
  intro N hN F hf u z j k q hq g hg h
  have h₁ := h₀.trans_le (Nat.cast_le.mpr hN)
  have hp : (0:ℝ) < N := lt_trans (by positivity) h₁
  have h₂ : (L + 2^t : ℝ) / N ≤ ε/2 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [(div_lt_iff₀ he).mp h₁]
  obtain ⟨S,hS,hs⟩ := hf.step u
  obtain ⟨U,hU,h₃⟩ := sparse S hS t r
  obtain ⟨V,hV,hv⟩ := h
  let W := U ∪ V.image (fun n => r*n)
  have hw : W.card ≤ L := (card_union_le _ _).trans
    (Nat.add_le_add hU (card_image_le.trans hV))
  let E := fun n => if n ∉ W ∧ BalancedMerger t r n then (0:ℝ) else 1
  have hE (n : ℕ) : E n ∈ Set.Icc (0:ℝ) 1 := by unfold E; split <;> simp
  have h0 (n : ℕ) (hn : n ∉ W) (hm : BalancedMerger t r n) : E n = 0 :=
    ite_eq_left ⟨hn,hm⟩
  refine (row_error L t r N hr (Nat.cast_pos.mp hp) _ _ E hE W hw h0 ?_).trans
    ((add_le_add h₂ ht).trans_eq (add_halves ε))
  intro i hi n
  unfold E
  split
  · rename_i hs
    obtain ⟨hn,hu⟩ := hs
    have h₄ : n ∉ V := fun hn' => hn (mem_union_right _ (mem_image_of_mem _ hn'))
    have h₅ (x : ℕ) (hx : x < r) (l : ℕ) (hl : l < t) :
        Regular a b F u (shortcut^[l] (r*n+x)) :=
      hs _ (h₃ _ (fun h => hn (mem_union_left _ h)) x hx l hl)
    rw [hv n h₄, Nat.add_comm i, hf.merger u z j k t r _ h₅ hu i hi,
      hf.merger u z j k t r _ h₅ hu q hq, sub_self, abs_zero]
  · obtain ⟨h₃,h₄⟩ := hf.bound u z j k (i+r*n)
    obtain ⟨h₅,h₆⟩ := hg n
    rw [abs_le]
    constructor <;> linarith

end Collatz.Phase
