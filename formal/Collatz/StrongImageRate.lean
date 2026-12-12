import Collatz.StrongImage
import Collatz.StrongEntropy

/-!
# Four successive descents for the joint image

Each descent uses at most 15/14 times its current rank in shortcut steps.
The same recurrence works for any further estimate at the reduced rank.
-/

namespace Collatz.Barrier.Strong

open Finset Trace
open scoped Classical

/-- Uniform bound for every translate and every time at least b/14 times the rank. -/
def ImageRate (b : ℕ) (x : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, b*k ≤ 14*t →
    ((jointImage t s k).card:ℝ) ≤ K*x^k

private theorem rank_estimate {k m : ℕ} (hk : 14000*m ≤ k)
    (hk' : k < 14000*(m+1)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((2:ℝ)^a)^(k-6*m/5+1) ≤ 16 * ((2:ℝ)^(a*(999915/1000000)))^k := by
  have h₁ : 1000000*(k-6*m/5+1) ≤ 999915*k + 4000000 := by omega
  have h₂ : (1000000:ℝ)*((k-6*m/5+1:ℕ):ℝ) ≤ 999915*(k:ℝ) + 4000000 := by
    exact_mod_cast h₁
  have h₃ : a*((k-6*m/5+1:ℕ):ℝ) ≤ 4 + a*(999915/1000000)*k := by
    linarith only [ha', mul_le_mul_of_nonneg_left h₂ ha]
  rw [← Real.rpow_mul_natCast, ← Real.rpow_mul_natCast,
    show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h₃
  all_goals norm_num

/-- An image estimate at exponent a feeds one more translated barrier test. -/
theorem image_descent (h : UniformRate) {b : ℕ} {a x : ℝ}
    (hi : ImageRate b (2^a)) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : (19314502/10000000:ℝ) ≤ x)
    (hx' : (2:ℝ)^(a*(999915/1000000)) < x) : ImageRate (b+15) x := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨D,hD,hd⟩ := hi
  obtain ⟨E,hE,he⟩ := absorb _ _ (by positivity) hx' 2
  have hxpos : 1 ≤ x := le_trans (by norm_num) hx
  have hv : 0 < x := by linarith
  let H := (2:ℝ)^14000
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H+(C+64*D*E), by positivity, ?_⟩
  intro k s t ht
  rw [add_mul H]
  let m := k/14000
  have hk : 14000*m ≤ k := by unfold m; omega
  have hk' : k < 14000*(m+1) := by unfold m; omega
  by_cases hsmall : m = 0
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hc' : (jointImage t s k).card ≤ 2^k := card_image_le.trans (by simp)
    apply (Nat.cast_le (α := ℝ) |>.mpr hc').trans
    push_cast
    apply (show (2:ℝ)^k ≤ H from pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 14000)).trans
    exact le_mul_of_one_le_right hH.le (one_le_pow₀ hxpos)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [add_mul C]
  rw [Nat.add_mul] at ht
  have ht' : k+1000*m ≤ t := by omega
  have he' (v u : ℕ) (hv' : t ≤ v + (k+1000*m)) :
      ((jointImage v u (k-6*m/5+1)).card:ℝ) ≤ D*((2:ℝ)^a)^(k-6*m/5+1) := by
    apply hd
    exact (Nat.mul_le_mul_left b (show k-6*m/5+1 ≤ k by omega)).trans (by omega)
  apply (image_step hk ht' he').trans
  apply add_le_add
  · apply (hc k m s hk hk').trans
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hx) _) hC.le
  · have hl : ((k+1000*m+1:ℕ):ℝ) ≤ 2*((k:ℝ)+1) := by
      exact_mod_cast (show k+1000*m+1 ≤ 2*(k+1) by omega)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2)
      (mul_le_mul_of_nonneg_left (rank_estimate hk hk' ha ha') hD.le)
      (by positivity) (by positivity)).trans
    calc
      _ = 64*D*(((k:ℝ)+1)^2 * ((2:ℝ)^(a*(999915/1000000)))^k) := by ring
      _ ≤ 64*D*(E*x^k) := mul_le_mul_of_nonneg_left (he k) (by positivity)
      _ = _ := by ring


end Collatz.Barrier.Strong
