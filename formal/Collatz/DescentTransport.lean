import Collatz.Descent

/-!
# Reconstruction through a descent stage

Measure the relative error in units of the reciprocal of the next
threshold. Each step before the crossing adds at most one such unit.
-/

namespace Collatz.Descent

/-- Clear denominators after a step whose affine correction is at most
one threshold unit of the new endpoint. -/
private theorem scale_step {X Y P A c d : ℕ}
    (h : X ≤ Y ∧ P * Y ≤ P * X + A * Y)
    (hd : P * d ≤ c * Y + d) :
    c * X ≤ c * Y + d ∧
    P * (c * Y + d) ≤ P * (c * X) + (A + 1) * (c * Y + d) := by
  refine ⟨(Nat.mul_le_mul_left c h.1).trans (Nat.le_add_right _ _), ?_⟩
  have h₁ := Nat.mul_le_mul_left c h.2
  have h₂ := Nat.mul_le_mul_left A (Nat.le_add_right (c * Y) d)
  linarith only [h₁, h₂, hd]

private theorem shortcut_cleared (v : ℕ) :
    2 * shortcut v = 3 ^ (v % 2) * v + v % 2 := by
  unfold shortcut
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

private theorem transport_steps {n t v s P A j : ℕ}
    (h : 3 ^ s * n ≤ 2 ^ t * v ∧
      P * (2 ^ t * v) ≤ P * (3 ^ s * n) + A * (2 ^ t * v))
    (hp : ∀ i < j, P < shortcut^[i] v) :
    ∃ r : ℕ, 3 ^ r * n ≤ 2 ^ (t + j) * shortcut^[j] v ∧
      P * (2 ^ (t + j) * shortcut^[j] v) ≤
        P * (3 ^ r * n) + (A + j) * (2 ^ (t + j) * shortcut^[j] v) := by
  induction j with
  | zero => exact ⟨s, h⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih fun i hi => hp i (Nat.lt_succ_of_lt hi)
    let y := shortcut^[j] v
    let c : ℕ := 3 ^ (y % 2)
    let d : ℕ := 2 ^ (t + j) * (y % 2)
    have hc : 1 ≤ c := Nat.pow_pos (by decide)
    have h₀ : P * (y % 2) ≤ y := by
      have hy : P < y := hp j (Nat.lt_succ_self j)
      rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [h', hy.le]
    have hd : P * d ≤ c * (2 ^ (t + j) * y) + d := by
      calc
        P * d = 2 ^ (t + j) * (P * (y % 2)) := mul_left_comm _ _ _
        _ ≤ 2 ^ (t + j) * y := Nat.mul_le_mul_left _ h₀
        _ ≤ c * (2 ^ (t + j) * y) := Nat.le_mul_of_pos_left _ hc
        _ ≤ _ := Nat.le_add_right _ _
    have he : 2 ^ (t + j.succ) * shortcut^[j.succ] v =
        c * (2 ^ (t + j) * y) + d := by
      rw [Nat.add_succ, pow_succ, Function.iterate_succ_apply', mul_assoc,
        shortcut_cleared, mul_add, mul_left_comm]
    refine ⟨y % 2 + r, ?_⟩
    rw [he, pow_add, mul_assoc, Nat.add_succ]
    exact scale_step hr hd

/-- The next rank is strictly lower, so the previous error uses at most
half of its original number of units at the new rank. -/
private theorem rescale {q p n t v s : ℕ} (hp : p < q) (h : Near q n t v s) :
    2 ^ p * (2 ^ t * v) ≤
    2 ^ p * (3 ^ s * n) + (2 * (q + 1)) * (2 ^ t * v) := by
  have hq' : 2 * 2 ^ p ≤ 2 ^ q := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hp
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le h.1
  have h' := h.2
  rw [hg, mul_add] at h'
  have h'' := (Nat.mul_le_mul_right g hq').trans (Nat.le_of_add_le_add_left h')
  rw [hg]
  linarith only [h'']

theorem near_advance_wide {q p n t v s j : ℕ} (hq : 8 ≤ q) (hl : 9*q ≤ 10*p+9) (hu : p < q)
    (h : Near q n t v s) (hj : j ≤ q)
    (hp : ∀ i < j, 2 ^ p < shortcut^[i] v) :
    ∃ s' : ℕ, Near p n (t + j) (shortcut^[j] v) s' := by
  obtain ⟨r, hr, hcost⟩ :=
    transport_steps (s := s) (t := t) (n := n) ⟨h.1, rescale hu h⟩ hp
  have hbound : 2 * (q + 1) + j ≤ 4 * (p + 1) := by
    omega
  exact ⟨r, hr, hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbound) _)⟩

theorem near_advance_to {q p n t v s j : ℕ} (hq : 8 ≤ q) (hl : lowerRank q ≤ p) (hu : p < q)
    (h : Near q n t v s) (hj : j ≤ q)
    (hp : ∀ i < j, 2 ^ p < shortcut^[i] v) :
    ∃ s' : ℕ, Near p n (t + j) (shortcut^[j] v) s' :=
  near_advance_wide hq (by unfold lowerRank at hl; omega) hu h hj hp

theorem near_advance {q n t v s j : ℕ} (hq : 8 ≤ q)
    (h : Near q n t v s) (hj : j ≤ q)
    (hp : ∀ i < j, 2 ^ (lowerRank q) < shortcut^[i] v) :
    ∃ s' : ℕ, Near (lowerRank q) n (t + j) (shortcut^[j] v) s' :=
  near_advance_to hq le_rfl (lowerRank_lt (by omega)) h hj hp

end Collatz.Descent
