import Collatz.TritChecks
import Collatz.TritLift

/-!
# Propagating the finite certificate to all ternary depths
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


private theorem main_weight {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    p * (U (2*c) (2*x) : ℝ) + b * (W (2*c) (2*x) : ℝ) ≤ W c x := by
  have h : 1709000051 * (U (2*c) (2*x) : ℝ) + 1000000000 * W (2*c) (2*x) ≤
      2709000051 * W c x := by exact_mod_cast W_bound_step hc x
  unfold b p
  linarith only [h]

private theorem aux_weight {c d : ℕ} (hc : c%3 ≠ 0) (hd : 2*d % 729 = c%729) (x : ℕ) :
    b * (U d x : ℝ) + p * (if (x+d)%3 = 1 then 3 * (A d ((x+d)/3) : ℝ) else 0) ≤ U c x := by
  have h := U_bound_step hc hd x
  unfold b p
  split_ifs at * <;>
    replace h := Nat.cast_le (α := ℝ) |>.mpr h <;>
    push_cast at h <;> linarith only [h]

private theorem square_weight {d : ℕ} (hd : d%3 ≠ 0) (x : ℕ) :
    (W d x : ℝ)^2 + (W d (x+243) : ℝ)^2 + (W d (x+486) : ℝ)^2 ≤
      (3 * (A d x : ℝ))^2 * rate := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (square_bound hd x)
  push_cast at h
  unfold rate
  linarith only [h]

def MainBound (n : ℕ) : Prop :=
  ∀ u v c x : ℕ, c%3 ≠ 0 → massSq n x (mainMass (n+6) u v c) ≤ (W c x : ℝ)^2 * rate^n

def AuxBound (n : ℕ) : Prop :=
  ∀ u v c x : ℕ, c%3 ≠ 0 → massSq n x (auxMass (n+6) u v c) ≤ (U c x : ℝ)^2 * rate^n

private theorem three_lifts {n : ℕ} (ih : MainBound n) (u v d x : ℕ) (hd : d%3 ≠ 0) :
    massSq (n+1) x (fun y =>
      if (y+d)%3 = 1 then mainMass (n+6) u v d ((y+d)/3) else 0) ≤
      (if (x+d)%3 = 1 then 3 * (A d ((x+d)/3) : ℝ) else 0)^2 * rate^(n+1) := by
  have he (i : ℕ) : (x+729*i+d)%3 = (x+d)%3 := by omega
  have hdv (i : ℕ) : (x+729*i+d)/3 = (x+d)/3 + 243*i := by omega
  by_cases h : (x+d)%3 = 1
  · simp only [massSq, he, hdv, h, ↓reduceIte]
    let r := (x+d)/3
    rw [massSq_step]
    apply (add_le_add (add_le_add (ih u v d r hd) (ih u v d (r+243) hd))
      (ih u v d (r+486) hd)).trans
    rw [← add_mul, ← add_mul, pow_succ' rate, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (square_weight hd r) (pow_nonneg rate_pos.le _)
  · simp [massSq, he, h]

private theorem aux_next {n : ℕ} (ih : MainBound n) : AuxBound (n+1) := by
  intro u v
  induction v with
  | zero =>
    intro c x _
    have := rate_pos
    simp only [massSq, show n+1+6 = n+6+1 by rfl, auxMass_nil, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  | succ v ihv =>
    intro c x hc
    obtain ⟨d,hd⟩ := unit_half (n+6+1) c
    have hr : 2*d % 729 = c%729 := hd.of_dvd
      (by exact pow_dvd_pow 3 (show 6 ≤ n+6+1 by omega))
    have hu : d%3 ≠ 0 := by omega
    refine combine (n+1) x _ (auxMass (n+6+1) u v d)
      (fun y => if (y+d)%3 = 1 then mainMass (n+6) u v d ((y+d)/3) else 0)
      b p _ _ _ b_pos.le p_pos.le (Nat.cast_nonneg _) ?_ (aux_weight hc hr x)
      (fun _ => auxMass_nonneg ..) (fun y => aux_step _ _ _ _ _ y hd) (ihv d x hu)
      (three_lifts ih u v d x hu)
    split <;> positivity

private theorem main_next {n : ℕ} (hs : AuxBound (n+1)) : MainBound (n+1) := by
  intro u
  induction u with
  | zero =>
    intro v c x _
    have := rate_pos
    simp only [massSq, show n+1+6 = n+6+1 by rfl, mainMass_nil, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  | succ u ihu =>
    intro v c x hc
    have hd : 2*c%3 ≠ 0 := by omega
    refine combine (n+1) x _ (fun i => auxMass (n+6+1) u v (2*c) (2*i))
      (fun i => mainMass (n+6+1) u v (2*c) (2*i)) p b _ _ _ p_pos.le b_pos.le
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (main_weight hc x)
      (fun _ => mainMass_nonneg ..) (main_step _ _ _ _) ?_ ?_
    · exact (massSq_double (n+1) x _ (fun _ _ h => auxMass_congr u v (2*c) h)).trans
        (hs u v (2*c) (2*x) hd)
    · exact (massSq_double (n+1) x _ (fun _ _ h => mainMass_congr u v (2*c) h)).trans
        (ihu v (2*c) (2*x) hd)

theorem all_lifts (n : ℕ) : MainBound n := by
  induction n with
  | zero =>
    intro u v c x _
    exact massSq_zero x (mainMass_nonneg ..) (mainMass_le ..) (by
      exact_mod_cast (W_bound c x).1)
  | succ n ih => exact main_next (aux_next ih)

end Collatz.Trit
