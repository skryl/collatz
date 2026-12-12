import Collatz.TritPeel

/-!
# Two recursions for pairs of finite parity words
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


private theorem ending_nil (m : ℕ) : ending 0 (m+1) = ∅ := by
  ext z
  simp [ending, oddInputs]

theorem mainMass_nil (m v c x : ℕ) : mainMass (m+1) 0 v c x = 0 := by
  simp [mainMass, mainPairs, ending_nil]

theorem auxMass_nil (m u c x : ℕ) : auxMass (m+1) u 0 c x = 0 := by
  simp [auxMass, auxPairs, ending_nil]

theorem main_step (m u v c x : ℕ) :
    mainMass (m+1) (u+1) v c x ≤
      p * auxMass (m+1) u v (2*c) (2*x) + b * mainMass (m+1) u v (2*c) (2*x) := by
  let S := mainPairs (m+1) (u+1) v c x
  let f : ℕ × ℕ → ℕ × ℕ := fun z => (z.1 % 2^u,z.2)
  let E : ℕ × ℕ → Prop := fun z => digit u z.1 = 0
  have hi : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro i hi j hj he
    have h := Prod.mk.inj he
    exact Prod.ext (peel_inj (mem_product.mp (mem_filter.mp hi).1).1
      (mem_product.mp (mem_filter.mp hj).1).1 h.1) h.2
  have hd (z : ℕ × ℕ) (hz : z ∈ S) :
      2 * shortcut^[u+1] z.1 ≡ (2*c) * shortcut^[v] z.2 + 2*x [MOD 3^(m+1)] := by
    rw [mul_assoc, ← mul_add]
    exact ((mem_filter.mp hz).2).mul_left _
  have h₀ : (S.filter E).card ≤ (mainPairs (m+1) u v (2*c) (2*x)).card := by
    refine card_le_card_of_injOn f ?_ (hi.mono (filter_subset _ _))
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hh,hc⟩ := peel_even hi he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hh,hj⟩,hc.trans (hd z hz)⟩
  have h₁ : (S.filter (fun z => ¬ E z)).card ≤
      (auxPairs (m+1) u v (2*c) (2*x)).card := by
    refine card_le_card_of_injOn f ?_ (hi.mono (filter_subset _ _))
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hh,hc⟩ := peel_odd hi he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hh,hj⟩,hc.trans (hd z hz)⟩
  have hc := Nat.add_le_add h₀ h₁
  rw [card_filter_add_card_filter_not] at hc
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hc) (wt_pos (u+1) (m+1)).le) (wt_pos v (m+1)).le).trans_eq
  rw [Nat.cast_add, auxMass, mainMass, Nat.add_sub_cancel, add_mul, add_mul]
  conv_lhs =>
    lhs
    rw [wt_even]
  conv_lhs =>
    rhs
    rw [wt_odd]
  ring

theorem aux_step (m u v c d x : ℕ) (hd : 2*d ≡ c [MOD 3^(m+1)]) :
    auxMass (m+1) u (v+1) c x ≤
      b * auxMass (m+1) u v d x +
      p * (if (x+d)%3 = 1 then mainMass m u v d ((x+d)/3) else 0) := by
  let S := auxPairs (m+1) u (v+1) c x
  let f : ℕ × ℕ → ℕ × ℕ := fun z => (z.1,z.2 % 2^v)
  let E : ℕ × ℕ → Prop := fun z => digit v z.2 = 0
  have hi : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro i hi j hj he
    have h := Prod.mk.inj he
    exact Prod.ext h.1 (peel_inj (mem_product.mp (mem_filter.mp hi).1).2
      (mem_product.mp (mem_filter.mp hj).1).2 h.2)
  have hr (z : ℕ × ℕ) (hz : z ∈ S) :
      3 * shortcut^[u] z.1 + 1 ≡ d * (2 * shortcut^[v+1] z.2) + x [MOD 3^(m+1)] := by
    rw [← mul_assoc, mul_comm d]
    exact (mem_filter.mp hz).2.trans ((hd.symm.mul_right _).add_right _)
  have h₀ : (S.filter E).card ≤ (auxPairs (m+1) u v d x).card := by
    refine card_le_card_of_injOn f ?_ (hi.mono (filter_subset _ _))
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hh,hc⟩ := peel_even hj he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hh⟩,
      (hr z hz).trans ((hc.symm.mul_left _).add_right _)⟩
  have ho (z : ℕ × ℕ) (hz : z ∈ S.filter (fun z => ¬ E z)) :
      (x+d)%3 = 1 ∧ f z ∈ mainPairs m u v d ((x+d)/3) := by
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hh,hc⟩ := peel_odd hj he
    obtain ⟨ha,hb⟩ := untrit ((hr z hz).trans ((hc.symm.mul_left d).add_right x))
    exact ⟨ha,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hh⟩,hb⟩⟩
  have h₁ : (S.filter (fun z => ¬ E z)).card ≤
      if (x+d)%3 = 1 then (mainPairs m u v d ((x+d)/3)).card else 0 := by
    split
    · exact card_le_card_of_injOn f (fun z hz => (ho z hz).2) (hi.mono (filter_subset _ _))
    · rename_i hn
      exact le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
        (fun z hz => hn (ho z hz).1)))
  have hc := Nat.add_le_add h₀ h₁
  rw [card_filter_add_card_filter_not] at hc
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hc) (wt_pos u m).le) (wt_pos (v+1) (m+1)).le).trans_eq
  rw [Nat.cast_add, auxMass, Nat.add_sub_cancel, add_mul, add_mul]
  conv_lhs =>
    lhs
    rw [wt_even]
  conv_lhs =>
    rhs
    rw [wt_odd]
  split_ifs <;> simp only [mainMass, Nat.cast_zero] <;> ring

end Collatz.Trit
