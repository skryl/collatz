import Collatz.ForcedTimes

/-!
# Separating two surviving paths after arbitrary deletions
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

private theorem free_target {z H : ℕ} (S : Finset ℕ) (hh : 3*S.card+2 ≤ H) :
    ∃ y : ℕ, z ≤ y ∧ y < z+H ∧ y%3 ≠ 0 ∧ y ∉ S := by
  let a := if z%3=0 then z+1 else z
  have h₁ : z ≤ a ∧ a ≤ z+1 ∧ a%3 ≠ 0 := by unfold a; split <;> omega
  by_contra! h
  have hi : (range (S.card+1)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun i => a+3*i)
    · intro i hn
      have := mem_range.mp hn
      exact h (a+3*i) (by omega) (by omega) (by omega)
    · intro i _ j _ he
      dsimp at he
      omega
  rw [card_range] at hi
  omega

theorem Contains.after_delete {n D t j z H : ℕ} (h : Contains n D t j z H)
    (hz : 5 ≤ z) (E : Finset ℕ) (hs : 3*E.card+5 ≤ H) :
    ∃ x y : ℕ, n ≤ x ∧ x < n+D ∧ x ∉ E ∧ n ≤ y ∧ y < n+D ∧ y ∉ E ∧ Apart t j x y := by
  let S := E.image (shortcut^[t])
  have hS : S.card ≤ E.card := card_image_le
  obtain ⟨a,ha,ha',ha₃,haS⟩ := free_target (z := z) (H := H) S (by omega)
  have hS' := card_insert_le a S
  obtain ⟨b,hb,hb',hb₃,hbS⟩ := free_target (z := z) (H := H) (insert a S) (by omega)
  obtain ⟨x,hx,hx',_,ha₁,ha₂⟩ := h a ha ha' ha₃
  obtain ⟨y,hy,hy',_,hb₁,hb₂⟩ := h b hb hb' hb₃
  have hne : b ≠ a := fun e => hbS (mem_insert.mpr (.inl e))
  refine ⟨x,y,hx,hx',?_,hy,hy',?_,ha₂,hb₂,?_,?_,?_⟩
  · exact fun he => haS (mem_image.mpr ⟨x,he,ha₁⟩)
  · exact fun he => hbS (mem_insert.mpr (.inr (mem_image.mpr ⟨y,he,hb₁⟩)))
  all_goals omega

/-- The clocks work for every location and every subsequent deletion.
Only the two surviving inputs depend on these choices. -/
theorem deletions {κ u β : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hu : 0 < u) (hβ : 0 ≤ β) (hlim : u*(κ*Real.log 2-Real.log 3)+β < 1) :
    ∀ᶠ D : ℕ in atTop, ∃ t j : ℕ, u*Real.log D < j ∧ κ*j ≤ t ∧
      ∀ (n : ℕ) (E : Finset ℕ), 3*(E.card:ℝ) ≤ (D:ℝ)^β →
      ∃ x y : ℕ, n ≤ x ∧ x < n+D ∧ x ∉ E ∧ n ≤ y ∧ y < n+D ∧ y ∉ E ∧
        Apart t j x y := by
  filter_upwards [all_windows hκ he hu hβ hlim 5] with D hd
  obtain ⟨t,j,hj,ht,hp⟩ := hd
  refine ⟨t,j,hj,ht,?_⟩
  intro n E hE
  obtain ⟨z,hz,hw⟩ := hp n
  have hs : 3*E.card ≤ ⌊(D:ℝ)^β⌋₊ := Nat.le_floor (by push_cast; exact hE)
  exact hw.after_delete hz E (by omega)

theorem Contains.propagate {n D t j z H : ℕ} (h : Contains n D t j z H)
    (hm : Misses D n) (y : ℕ) (hy : z ≤ y) (hy' : y < z+H) (hu : y%3 ≠ 0) :
    Fails y := by
  obtain ⟨x,hx,hx',_,ht,_⟩ := h y hy hy' hu
  have hf := hm (x-n) (by omega)
  rw [Nat.add_sub_of_le hx] at hf
  rw [← ht, fails_shortcut_iterate]
  exact hf

end Collatz.Carry.Forced
