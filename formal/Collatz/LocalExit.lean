import Collatz.PairDescent

/-!
# Local exit budgets for a pair of trajectories

Charge a descent by the sum of the holding weights in its own interval.
The potential below uses two overlapping partial sums. Their increments
pay exactly for the two halves of a descent interval. As a result one
can descend through many intervals without paying a logarithmic error
on every trial.
-/

namespace Collatz.Pair

open Finset

/-- Twice the holding weights on the gap levels in (lo, hi]. -/
def intervalWeight (lo hi : ℕ) : ℕ := 2 * ∑ j ∈ Ioc lo hi, (v j + 2)

/-- Time allowed for one descent trial of radius b about G. -/
def exitCost (b G : ℕ) : ℕ := 6 * b * (1 + intervalWeight (G - b) (G + b))

/-- Potential paying for subsequent trials of the same radius. -/
def cost (b G : ℕ) : ℕ :=
  6 * b * (G + intervalWeight 0 G + intervalWeight 0 (G + b))

theorem exitCost_pos {b : ℕ} (hb : 0 < b) (G : ℕ) : 0 < exitCost b G := by
  unfold exitCost
  positivity

private theorem intervalWeight_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalWeight a b + intervalWeight b c = intervalWeight a c := by
  unfold intervalWeight
  rw [← mul_add, ← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
    Ioc_union_Ioc_eq_Ioc hab hbc]

private theorem intervalWeight_mono : Monotone (intervalWeight 0) := by
  intro i j h
  rw [← intervalWeight_add (Nat.zero_le i) h]
  exact Nat.le_add_right _ _

theorem cost_mono (b : ℕ) : Monotone (cost b) := by
  intro i j h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h (intervalWeight_mono h))
    (intervalWeight_mono (Nat.add_le_add_right h b)))

/-- The potential drop pays for the full trial, even after an early exit. -/
theorem exitCost_add_cost_le {b G : ℕ} (hG : b ≤ G) :
    exitCost b G + cost b (G - b) ≤ cost b G := by
  by_cases hb : b = 0
  · simp [hb, exitCost, cost]
  rw [exitCost, cost, cost, ← Nat.mul_add, Nat.sub_add_cancel hG]
  apply Nat.mul_le_mul_left
  have h := intervalWeight_add (Nat.zero_le (G - b)) (show G - b ≤ G + b by omega)
  omega

theorem cost_le (b G : ℕ) : cost b G ≤ 114 * b * (b + G) := by
  have h₁ : intervalWeight 0 G ≤ 9 * G := sum_holding_initial_le _
  have h₂ : intervalWeight 0 (G + b) ≤ 9 * (G + b) := sum_holding_initial_le _
  rw [cost, show 114 * b * (b + G) = 6 * b * (19 * (b + G)) by ring]
  apply Nat.mul_le_mul_left
  omega

/-- The logarithmic surcharge is needed only when a pause increases the gap. -/
theorem cost_add_le (b G a : ℕ) :
    cost b (G + a) ≤ cost b G + 114 * b * (a + Nat.log 2 (G + a + b) + 1) := by
  have h₁ : intervalWeight G (G + a) ≤ 9 * a + 1 + 2 * Nat.log 2 (G + a) :=
    sum_holding_le G a
  have h₂ : intervalWeight (G + b) (G + a + b) ≤
      9 * a + 1 + 2 * Nat.log 2 (G + a + b) := by
    rw [show G + a + b = G + b + a by omega]
    exact sum_holding_le (G + b) a
  have h₃ := Nat.log_mono_right (b := 2) (Nat.le_add_right (G + a) b)
  rw [cost, cost, show 114 * b = 6 * b * 19 by ring, Nat.mul_assoc (6 * b) 19,
    ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have h₄ := intervalWeight_add (Nat.zero_le G) (Nat.le_add_right G a)
  have h₅ := intervalWeight_add (Nat.zero_le (G + b)) (show G + b ≤ G + a + b by omega)
  omega

/-- The actual sum in this interval suffices in place of a uniform
bound in terms of its highest gap. -/
theorem green_le_intervalWeight (lo hi k : ℕ) :
    green lo hi k ≤ ↑((k - lo) * intervalWeight lo hi : ℕ) := by
  have h : (∑ j ∈ Ioc lo hi, 2 * min (k - lo) (j - lo) * (v j + 2)) ≤
      (k - lo) * intervalWeight lo hi := by
    rw [intervalWeight, mul_sum, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_assoc, mul_comm (k - lo)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (min_le_left _ _))
  exact Nat.cast_le.mpr h

/-- Lower exit within a locally priced trial. For a gap less than b,
one can simply choose G = b and use the interval (0, 2b). -/
theorem fair_local_exit {b G : ℕ} (hb : 0 < b) (hG : b ≤ G)
    (s : State) (hs : s.1 ≤ G) :
    1 / 3 ≤ fair (exitStep (G - b) (G + b)) (exitCost b G) (atMost (G - b)) s := by
  by_cases h : s.1 ≤ G - b
  · rw [fair_exit_fixed (by omega)]
    simp [atMost, h]
    norm_num
  have ht := exitCost_pos hb G
  apply le_trans _ (fair_exit_lower_green ht s (by omega) (by omega))
  have hr : (1 : ℝ) / 2 ≤
      ((↑(G + b : ℕ) : ℝ) - s.1) / ((↑(G + b : ℕ) : ℝ) - ↑(G - b : ℕ)) := by
    have h₀ : (0 : ℝ) < ↑(G + b : ℕ) - ↑(G - b : ℕ) :=
      sub_pos.mpr (by exact_mod_cast (show G - b < G + b by omega))
    apply (le_div_iff₀ h₀).mpr
    rw [Nat.cast_add, Nat.cast_sub hG]
    linarith only [show (s.1 : ℝ) ≤ G by exact_mod_cast hs]
  have hpen : green (G - b) (G + b) s.1 / exitCost b G ≤ (1 : ℝ) / 6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hm := (green_le_intervalWeight (G - b) (G + b) s.1).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _
        (show s.1 - (G - b) ≤ b by omega)))
    rw [exitCost]
    push_cast at hm ⊢
    linarith only [hm, Nat.cast_nonneg (α := ℝ) b]
  linarith only [hr, hpen]

end Collatz.Pair
