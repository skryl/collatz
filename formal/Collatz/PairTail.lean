import Collatz.PairGreen
import Collatz.PairVisits
import Collatz.PairSmall
import Mathlib.Data.Nat.Sqrt

/-!
# A uniform survival bound for two paths

The potential below is evaluated on individual binary digits. No infinite
sample space or unbounded stopping theorem is needed. The three terms pay
for reaching the upper boundary, holding at positive levels, and returns
to zero before absorption.
-/

namespace Collatz.Pair

private noncomputable def timer (H : ℕ) : State → ℝ :=
  settle (green 0 H) (fun _ => 1)

private theorem timer_nonneg (H : ℕ) (s : State) : 0 ≤ timer H s :=
  settle_nonneg _ _ _

private theorem timer_le (H : ℕ) (s : State) : timer H s ≤ 9 * H * s.1 :=
  (settle_le (green_nonneg 0 H) (fun _ => zero_le_one) s).trans (green_le_initial H s.1)

private theorem timer_drop (H : ℕ) (s : State) (hk : 0 < s.1) (hH : s.1 ≤ H) :
    (timer H (step s false) + timer H (step s true)) / 2 + 1 ≤ timer H s := by
  apply settle_step (green_nonneg 0 H) (fun _ => zero_le_one) s hk
  rw [one_mul]
  exact (green_diff hk hH).le

private theorem gap_mean (s : State) (hk : 0 < s.1) :
    ((step s false).1 : ℝ) + (step s true).1 = 2 * s.1 := by
  suffices (step s false).1 + (step s true).1 = 2 * s.1 by exact_mod_cast this
  by_cases hc : s.2 % 2 = 0 <;> simp [step, hc, hk.ne'] <;> omega

private theorem gap_zero (s : State) (hk : s.1 = 0) (b : Bool) :
    ((step s b).1 : ℝ) ≤ 1 := by
  cases b <;> by_cases hc : s.2 % 2 = 0 <;> simp [step, hc, hk]

private noncomputable def barrier (H : ℕ) (V : State → ℝ) (s : State) : ℝ :=
  H * (s.1 : ℝ) + timer H s + 11 * H * V s

private theorem barrier_lower (H : ℕ) {V : State → ℝ} (hv : ∀ s, 0 ≤ V s) (s : State) :
    H * (s.1 : ℝ) ≤ barrier H V s :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (timer_nonneg _ _))
    (mul_nonneg (by positivity) (hv s))

private theorem barrier_drop {H : ℕ} (hH : 0 < H) {V : State → ℝ}
    (s : State) (h : s.1 < H)
    (hd : (V (step s false) + V (step s true)) / 2 +
      (if s.1 = 0 then 1 else 0) ≤ V s) :
    (barrier H V (step s false) + barrier H V (step s true)) / 2 + 1 ≤ barrier H V s := by
  have hV := mul_le_mul_of_nonneg_left hd (show 0 ≤ 11 * (H : ℝ) by positivity)
  unfold barrier
  rcases Nat.eq_zero_or_pos s.1 with hk | hk
  · rw [ite_eq_left hk] at hV
    have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have h₂ (b : Bool) : (H : ℝ) * (step s b).1 ≤ H := by
      exact mul_le_of_le_one_right (by positivity) (gap_zero s hk b)
    rw [hk, Nat.cast_zero]
    linarith only [h₁, h₂ false, h₂ true, hV, timer_nonneg H s,
      timer_le H (step s false), timer_le H (step s true)]
  · rw [ite_eq_right hk.ne'] at hV
    have hmean := congrArg (fun x : ℝ => (H : ℝ) * x) (gap_mean s hk)
    linarith only [hmean, hV, timer_drop H s hk h.le]

theorem fair_alive_le_one (n : ℕ) (s : State) : fair step n alive s ≤ 1 :=
  fair_le step n (by intro x; unfold alive; split <;> norm_num) s

@[simp] theorem fair_alive_origin (n : ℕ) : fair step n alive (0, 0) = 0 := by
  induction n with
  | zero => simp [alive]
  | succ n ih => simp [fair_succ, ih]

/-- A finite-horizon comparison. Above the boundary we simply pay for
the entire remaining horizon, even if the pair later returns to zero. -/
private theorem horizon_le {H : ℕ} (hH : 0 < H) {V : State → ℝ} (hv : ∀ s, 0 ≤ V s)
    (hd : ∀ s, s ≠ (0, 0) → (V (step s false) + V (step s true)) / 2 +
      (if s.1 = 0 then 1 else 0) ≤ V s)
    (n : ℕ) (hn : n ≤ H * H) (s : State) :
    n * fair step n alive s ≤ barrier H V s := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact le_trans (by positivity) (barrier_lower H hv s)
  | succ n ih =>
    by_cases hs : s = (0,0)
    · subst s
      rw [fair_alive_origin, mul_zero]
      exact le_trans (by positivity) (barrier_lower H hv _)
    rcases lt_or_ge s.1 H with hk | hk
    · have hle : n ≤ H * H := Nat.le_of_succ_le hn
      have hnext := fair_alive_le_one (n+1) s
      rw [fair_succ] at hnext
      rw [Nat.cast_succ, fair_succ]
      linarith only [ih hle (step s false), ih hle (step s true),
        barrier_drop hH s hk (hd s hs), hnext]
    · refine (mul_le_of_le_one_right (by positivity) (fair_alive_le_one (n+1) s)).trans ?_
      apply le_trans _ (barrier_lower H hv s)
      exact_mod_cast hn.trans (Nat.mul_le_mul_left H hk)

theorem tailBound : TailBound := by
  obtain ⟨C, V, hc, hv, hu, hd⟩ := exists_visit_potential
  refine ⟨22 * (C+1), by positivity, ?_⟩
  intro n hn s
  let H := Nat.sqrt n + 1
  have hH : 0 < H := Nat.succ_pos _
  have hsq : n ≤ H * H := (Nat.lt_succ_sqrt n).le
  have hroot : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow]
    exact_mod_cast hn
  have hr : (H : ℝ) ≤ 2 * Real.sqrt n := by
    dsimp [H]
    push_cast
    linarith
  have hm := moment_nonneg s
  have hfac : 10 * (s.1 : ℝ) + 11 * V s ≤ 11 * (C+1) * (1 + s.1 + moment s) := by
    nlinarith [hu s, mul_nonneg hc hm, mul_nonneg hc (Nat.cast_nonneg (α := ℝ) s.1)]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt n by positivity)
  rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  calc
    _ ≤ barrier H V s := horizon_le hH hv hd n hsq s
    _ ≤ (H : ℝ) * (10 * s.1 + 11 * V s) := by
      unfold barrier
      linarith only [timer_le H s]
    _ ≤ (2 * Real.sqrt n) * (11 * (C+1) * (1 + s.1 + moment s)) :=
      mul_le_mul hr hfac (by have := hv s; positivity) (by positivity)
    _ = _ := by ring

theorem smallOffsets : SmallOffsets := smallOffsets_of_tailBound tailBound

end Collatz.Pair
