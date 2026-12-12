import Collatz.BiasWords

/-!
# Observing a short block at the central time
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- The time at which observation starts. -/
noncomputable def center (N : ℕ) : ℕ := ⌊rate 1 0 * bits N⌋₊

theorem center_le (N : ℕ) : (center N:ℝ) ≤ rate 1 0 * bits N := by
  have h : 0 < rate 1 0 := by unfold rate; exact div_pos (by norm_num) drift_pos
  exact Nat.floor_le (by positivity)

theorem center_lt (N : ℕ) : rate 1 0 * bits N < (center N:ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem mag (t n : ℕ) : |excess t n| ≤ t := by
  have hu : oddInputs t n ≤ t := by
    induction t generalizing n with
    | zero => exact le_rfl
    | succ t ih => rw [oddInputs]; have := ih (shortcut n); omega
  have hr : (oddInputs t n:ℝ) ≤ t := Nat.cast_le.mpr hu
  rw [excess, abs_le]
  constructor <;> linarith only [hr,Nat.cast_nonneg (α := ℝ) (oddInputs t n)]

theorem excess_add (t s n : ℕ) :
    excess (t+s) n = excess t n + excess s (shortcut^[t] n) := by
  rw [excess, excess, excess, oddInputs_add_steps,Nat.cast_add,Nat.cast_add]
  ring

theorem lipschitz_le {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    |excess b n - excess a n| ≤ (b:ℝ) - a := by
  have ht := excess_add a (b-a) n
  rw [Nat.add_sub_of_le h] at ht
  rw [ht,add_sub_cancel_left,← Nat.cast_sub h]
  exact mag _ _

theorem centered_bound {w : ℕ → ℝ} {N n z : ℕ} (hw : 1 ≤ w N)
    (h : ReachesShortcut z n) (hb : ¬Bad w z N n) :
    |excess (center N) n| ≤ 5 * w N := by
  obtain ⟨h₁,h₂⟩ := good_target h hb
  have h₃ : |(shortcutVisit z n:ℝ) - rate 1 0 * bits N| ≤ w N :=
    le_of_not_gt (fun hu => hb ⟨h,.inl hu⟩)
  have he := abs_sub_le (excess (center N) n) (excess (shortcutVisit z n) n) 0
  rw [sub_zero, sub_zero] at he
  apply he.trans
  rcases le_total (shortcutVisit z n) (center N) with hl|hl
  · linarith only [lipschitz_le hl n,h₂,(abs_le.mp h₃).1,center_le N,hw]
  · rw [abs_sub_comm]
    linarith only [lipschitz_le hl n,h₂,h₁,center_lt N,hw]

theorem center_rare {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => 5*w N < |excess (center N) n|) := by
  apply Rare.of_targets
  intro z hz
  apply (bad_rare hw hz).sub
  filter_upwards [(slack_atTop hw).eventually (eventually_ge_atTop 1)] with N hN n _ _ hn
  by_contra hb
  exact hn.2.not_ge (centered_bound hN hn.1 hb)

noncomputable def block (N t n : ℕ) : ℝ := excess t (shortcut^[center N] n)

/-- The estimates hold on one good set simultaneously in all lengths. -/
def BlocksGood (w : ℕ → ℝ) (N n : ℕ) : Prop :=
  ∀ t : ℕ, 2*w N ≤ (t:ℝ) →
    (Reaches n → |block N t n| ≤ 9*w N) ∧
    (Fails n → (t:ℝ) - 39*w N < 4*block N t n)

theorem block_law {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => ¬ BlocksGood w N n) := by
  apply ((center_rare hw).union ((rare_hit hw).union (rare_fail hw))).sub
  filter_upwards [(slack_atTop hw).eventually (eventually_ge_atTop 1)] with N hN n _ _ hn
  by_contra ha
  obtain ⟨h₀,h₁⟩ := not_or.mp ha
  obtain ⟨hh,hf⟩ := not_or.mp h₁
  have hb := abs_le.mp (le_of_not_gt h₀)
  apply hn
  intro t ht
  have hl : rate 1 0 * bits N + w N ≤ (↑(center N+t):ℝ) := by
    rw [Nat.cast_add]
    linarith only [center_lt N,hN,ht]
  unfold block
  constructor
  · intro h
    have hu := abs_le.mp (show |excess (center N+t) n| ≤ 4*w N from
      le_of_not_gt (fun he => hh ⟨h,_,hl,he⟩))
    rw [excess_add] at hu
    rw [abs_le]
    constructor <;> linarith only [hb.1,hb.2,hu.1,hu.2]
  · intro h
    have hu : ((center N+t:ℕ):ℝ) - rate 1 0 * bits N - 18*w N <
        4*excess (center N+t) n := lt_of_not_ge (fun he => hf ⟨h,_,hl,he⟩)
    rw [Nat.cast_add,excess_add] at hu
    linarith only [hu,hb.2,center_lt N,hN]

end Collatz.Bias
