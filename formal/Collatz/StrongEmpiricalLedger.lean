import Collatz.StrongEmpiricalShell

/-!
# Empirical frequencies of persistent labels
-/

namespace Collatz.Barrier.Strong

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

noncomputable def sample (P : ℕ → ℕ → Prop) (N i : ℕ) : ℝ :=
  (count (P i) N : ℝ) / N

noncomputable def labels (f : ℕ → ℕ) (R : ℕ) := (Icc 1 (2^R)).image f

/-- At most one mark can hold at each integer. All high marks absent
    from the initial labels survive until the first landing, unless
    they land at a power of two. -/
structure Ledger (P : ℕ → ℕ → Prop) (f : ℕ → ℕ) : Prop where
  unique : ∀ {i n}, P i n → f n = i
  persistent : Persistent f
  outside : ∀ {R n i}, 0 < n → P i n → i ∉ labels f R → BadLanding R (powers R) n

variable {P : ℕ → ℕ → Prop} {f : ℕ → ℕ}

theorem Ledger.count_union (h : Ledger P f) (F : Finset ℕ) (N : ℕ) :
    count (UnionOf P F) N = ∑ i ∈ F, count (P i) N := by
  induction F using Finset.induction_on with
  | empty => simp [count,anchors,UnionOf]
  | @insert i s hi ih =>
    have he : anchors (UnionOf P (insert i s)) N =
        anchors (P i) N ∪ anchors (UnionOf P s) N := by
      ext n
      simp only [mem_anchors,mem_union,UnionOf,mem_insert]
      grind
    have hd : Disjoint (anchors (P i) N) (anchors (UnionOf P s) N) := by
      refine disjoint_left.mpr fun n hn ht => ?_
      obtain ⟨j,hj,hp⟩ := (mem_anchors.mp ht).2.2
      have hw : i = j := (h.unique (mem_anchors.mp hn).2.2).symm.trans (h.unique hp)
      exact hi (hw.symm ▸ hj)
    rw [sum_insert hi, ← ih, count, he, card_union_of_disjoint hd]
    rfl

theorem Ledger.support (h : Ledger P f) {N R i : ℕ} (hn : N ≤ 2^R)
    (hi : i ∉ labels f R) : sample P N i = 0 := by
  have he : anchors (P i) N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hm
    obtain ⟨hl,hu,hp⟩ := mem_anchors.mp hm
    exact hi (mem_image.mpr ⟨n,mem_Icc.mpr ⟨hl,hu.trans hn⟩,h.unique hp⟩)
  simp [sample,count,he]

theorem Ledger.new_mass (h : Ledger P f) (hr : Rate) {r : ℝ} (hv : 9657251/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∀ R ≥ 8,
      (∑ i ∈ labels f (R+1) \ labels f R, sample P N i) ≤ K*r^R := by
  let c := r/(9657251/10000000)
  have hc : 1 < c := (one_lt_div (by norm_num)).mpr hv
  obtain ⟨K,hK,hp⟩ := uniform_prior hr c hc
  refine ⟨3*K,by positivity,?_⟩
  intro N R hR
  by_cases hn : 2^R ≤ N
  · unfold sample
    rw [← sum_div, ← Nat.cast_sum, ← h.count_union]
    have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le hn)
    apply (div_le_iff₀ hn').mpr
    let F := labels f (R+1) \ labels f R
    have hb : count (UnionOf P F) N ≤ count (BadLanding R (powers R)) N := by
      apply count_mono
      rintro n hl _ ⟨i,hi,hn⟩
      exact h.outside hl hn (mem_sdiff.mp hi).2
    apply ((Nat.cast_le.mpr hb).trans (hp R N hn (powers R))).trans
    unfold cost
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (powers_bound R (by omega))) (by positivity))
    rw [← show c * (9657251/10000000) = r by unfold c; ring, mul_pow c]
    exact le_of_eq (by ring)
  have hz : (∑ i ∈ labels f (R+1) \ labels f R, sample P N i) = 0 :=
    sum_eq_zero fun _ hi => h.support (le_of_not_ge hn) (mem_sdiff.mp hi).2
  rw [hz]
  have : 0 < r := by linarith
  positivity

end Collatz.Barrier.Strong
