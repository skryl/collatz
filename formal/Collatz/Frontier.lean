import Collatz.BlockStages
import Collatz.PairDescent

/-!
# The two extreme charges before a tie

Without a tie, the smallest and largest charges specify two paths
uniquely. No other path can overtake either of these in a single
step. On outcomes with no new tie and no loss of paths, the next
extreme pair is exactly the one obtained by advancing these paths.
The fair bit driving the first path may be the complement of the
common suffix bit, which does not change a sum over both outcomes.
-/

namespace Collatz.Block

/-- Integer version of the charge spread, including the empty family. -/
noncomputable def gap (S : Family) : ℕ :=
  if h : S.Nonempty then S.sup' h Prod.fst - S.inf' h Prod.fst else 0

theorem gap_cast (S : Family) : ((gap S : ℕ) : ℝ) = spread S := by
  unfold gap spread
  split
  · rename_i h
    obtain ⟨s, hs⟩ := h
    exact Nat.cast_sub ((Finset.inf'_le Prod.fst hs).trans (Finset.le_sup' Prod.fst hs))
  · exact Nat.cast_zero

private theorem next_bounds (u : Point) (b : Bool) :
    u.1 ≤ (next u b).1 ∧ (next u b).1 ≤ u.1 + 1 := by
  simp only [next]
  omega

theorem gap_advance_le (S : Family) (b : Bool) : gap (advance S b) ≤ gap S + 1 := by
  by_cases h : (advance S b).Nonempty
  · obtain ⟨v, hv, _⟩ := mem_advance.mp h.choose_spec
    have hS : S.Nonempty := ⟨v, hv⟩
    have hmax : (advance S b).sup' h Prod.fst ≤ S.sup' hS Prod.fst + 1 := by
      apply Finset.sup'_le
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_advance.mp hy
      exact (next_bounds x b).2.trans (Nat.add_le_add_right (Finset.le_sup' Prod.fst hx) 1)
    have hmin : S.inf' hS Prod.fst ≤ (advance S b).inf' h Prod.fst := by
      apply Finset.le_inf'
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_advance.mp hy
      exact (Finset.inf'_le Prod.fst hx).trans (next_bounds x b).1
    rw [gap, dite_eq_left h, gap, dite_eq_left hS]
    omega
  · rw [gap, dite_eq_right h]
    exact Nat.zero_le _

/-- A tie has two distinct endpoints of the same charge. -/
def Tie (S : Family) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u.1 = v.1

private theorem eq_of_charge {S : Family} (ht : ¬ Tie S) {u v : Point}
    (hu : u ∈ S) (hv : v ∈ S) (he : u.1 = v.1) : u = v := by
  by_contra hne
  exact ht ⟨u, hu, v, hv, hne, he⟩

theorem gap_pos {S : Family} (h : 2 ≤ S.card) (ht : ¬ Tie S) : 0 < gap S := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [gap, dite_eq_left hs]
  by_contra hn
  have hc : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    apply eq_of_charge ht hu hv
    have h₁ := Finset.inf'_le Prod.fst hu
    have h₂ := Finset.inf'_le Prod.fst hv
    have h₃ := Finset.le_sup' Prod.fst hu
    have h₄ := Finset.le_sup' Prod.fst hv
    omega
  omega

private noncomputable def low (S : Family) (h : S.Nonempty) : Point :=
  (Finset.exists_min_image S Prod.fst h).choose

private noncomputable def high (S : Family) (h : S.Nonempty) : Point :=
  (Finset.exists_max_image S Prod.fst h).choose

private theorem low_spec (S : Family) (h : S.Nonempty) :
    low S h ∈ S ∧ ∀ u ∈ S, (low S h).1 ≤ u.1 :=
  (Finset.exists_min_image S Prod.fst h).choose_spec

private theorem high_spec (S : Family) (h : S.Nonempty) :
    high S h ∈ S ∧ ∀ u ∈ S, u.1 ≤ (high S h).1 :=
  (Finset.exists_max_image S Prod.fst h).choose_spec

private theorem high_eq (S : Family) (h : S.Nonempty) :
    (high S h).1 = (low S h).1 + gap S := by
  have hlo := low_spec S h
  have hhi := high_spec S h
  have hinf : S.inf' h Prod.fst = (low S h).1 :=
    le_antisymm (Finset.inf'_le Prod.fst hlo.1) (Finset.le_inf' h Prod.fst hlo.2)
  have hsup : S.sup' h Prod.fst = (high S h).1 :=
    le_antisymm (Finset.sup'_le h Prod.fst hhi.2) (Finset.le_sup' Prod.fst hhi.1)
  have he := hlo.2 _ hhi.1
  rw [gap, dite_eq_left h, hinf, hsup]
  omega

/-- The lower endpoint is the first path for the fair pair chain. -/
noncomputable def extremes (S : Family) : Pair.State :=
  if h : S.Nonempty then Pair.raw (gap S) (low S h).2 (high S h).2 else (0, 0)

theorem extremes_fst (S : Family) : (extremes S).1 = gap S := by
  unfold extremes
  split
  · rfl
  · rename_i h
    rw [gap, dite_eq_right h]

private theorem next_mono {S : Family} (ht : ¬ Tie S) (b : Bool) {u v : Point}
    (hu : u ∈ S) (hv : v ∈ S) (hle : u.1 ≤ v.1) :
    (next u b).1 ≤ (next v b).1 := by
  rcases hle.eq_or_lt with he | hl
  · exact le_of_eq (congrArg (fun w => (next w b).1) (eq_of_charge ht hu hv he))
  · exact (next_bounds u b).2.trans (Nat.le_trans hl (next_bounds v b).1)

private theorem extremes_advance {S : Family} (h : 2 ≤ S.card) (ht : ¬ Tie S)
    (hs : S.Nonempty) (b : Bool) (ht' : ¬ Tie (advance S b)) :
    extremes (advance S b) = Pair.step (extremes S)
      (decide (((low S hs).2 + 3 ^ (low S hs).1 * b.toNat) % 2 = 1)) := by
  have hl := low_spec S hs
  have hh := high_spec S hs
  have hl' : next (low S hs) b ∈ advance S b := mem_advance.mpr ⟨_, hl.1, rfl⟩
  have hh' : next (high S hs) b ∈ advance S b := mem_advance.mpr ⟨_, hh.1, rfl⟩
  have hs' : (advance S b).Nonempty := ⟨_, hl'⟩
  have he₁ : low (advance S b) hs' = next (low S hs) b := by
    obtain ⟨hm, hmin⟩ := low_spec (advance S b) hs'
    apply eq_of_charge ht' hm hl'
    apply le_antisymm (hmin _ hl')
    obtain ⟨x, hx, he⟩ := mem_advance.mp hm
    rw [← he]
    exact next_mono ht b hl.1 hx (hl.2 x hx)
  have he₂ : high (advance S b) hs' = next (high S hs) b := by
    obtain ⟨hm, hmax⟩ := high_spec (advance S b) hs'
    apply eq_of_charge ht' hm hh'
    apply le_antisymm _ (hmax _ hh')
    obtain ⟨x, hx, he⟩ := mem_advance.mp hm
    rw [← he]
    exact next_mono ht b hx hh.1 (hh.2 x hx)
  have he := high_eq (advance S b) hs'
  rw [he₁, he₂] at he
  have hk := high_eq S hs
  have hpos := gap_pos h ht
  have hlift : Pair.raw (gap S)
      ((low S hs).2 + 3 ^ (low S hs).1 * b.toNat)
      ((high S hs).2 + 3 ^ (high S hs).1 * b.toNat) =
      Pair.raw (gap S) (low S hs).2 (high S hs).2 := by
    rw [hk]
    cases b
    · simp
    · simpa using Pair.raw_lift (low S hs).1 (gap S) (low S hs).2 (high S hs).2
  rw [extremes, dite_eq_left hs', he₁, he₂, extremes, dite_eq_left hs,
    ← hlift, Pair.step_raw, ite_eq_left (by omega)]
  simp only [next] at he ⊢
  congr 1
  omega

/-- Compare a one-bit family cost with a pair cost up to a tie or a merge.
When either occurs, the bound on the family cost must hold for every
comparison state. -/
theorem extremes_step (S : Family) (h : 2 ≤ S.card) (ht : ¬ Tie S)
    (f : Pair.State → ℝ) (F : Family → ℝ)
    (hb : ∀ b, (advance S b).card = S.card → ¬ Tie (advance S b) →
      F (advance S b) ≤ f (extremes (advance S b)))
    (hbad : ∀ b x, ((advance S b).card < S.card ∨ Tie (advance S b)) →
      F (advance S b) ≤ f x) :
    F (advance S false) + F (advance S true) ≤
      f (Pair.step (extremes S) false) + f (Pair.step (extremes S) true) := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbit (b : Bool) : F (advance S b) ≤ f (Pair.step (extremes S)
      (decide (((low S hs).2 + 3 ^ (low S hs).1 * b.toNat) % 2 = 1))) := by
    by_cases ht' : Tie (advance S b)
    · exact hbad b _ (Or.inr ht')
    rcases (card_advance_le S b).eq_or_lt with he | hl
    · rw [← extremes_advance h ht hs b ht']
      exact hb b he ht'
    · exact hbad b _ (Or.inl hl)
  have he : ((low S hs).2 + 3 ^ (low S hs).1) % 2 = ((low S hs).2 % 2 + 1) % 2 := by
    rw [Nat.add_mod, Pair.three_odd]
  have hsum := add_le_add (hbit false) (hbit true)
  rcases Nat.mod_two_eq_zero_or_one (low S hs).2 with ha | ha <;>
    simpa [he, ha, add_comm] using hsum

end Collatz.Block
