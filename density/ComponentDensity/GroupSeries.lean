import ComponentDensity.WindowSeries

/-!
# The final grouping

At index k the cost of the entire group is at most
64 C / k^(s-1/2). The p-series converges when s>3/2.
-/
namespace Collatz
open Finset

noncomputable def levelSeries (E : ℕ → Prop) (k : ℕ) :=
  prefixWeight E (4^(2^k))

theorem tilt_sqrt {k b : ℕ} (hk : 0<k) (hb : 2^k≤b) (hb' : b<2^(k+1)) :
    (tilt b:ℝ) ≤ 4*Real.sqrt k := by
  have hl := (Nat.log2_lt (Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hb))).mpr hb'
  have he : tilt b*tilt b≤16*k := by have := (tilt_square b).2;omega
  have hs : (tilt b:ℝ)^2≤16*k := by rw [sq];exact_mod_cast he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact hs

theorem levelSeries_step {E : ℕ → Prop} {C k : ℕ} {s : ℝ} (hk : 0<k)
    (h : ∀ b : ℕ, 2^k≤b → ∀ j : ℕ, 4^b≤j →
      (2:ℝ)^b * 2^k * (k:ℝ)^s * tally E 0 (2^j) ≤ C*(2:ℝ)^j) :
    levelSeries E (k+1) ≤ levelSeries E k + 64*C*(1/(k:ℝ)^(s-1/2)) := by
  let p := 8*(C:ℝ)*(4*Real.sqrt k)/((2:ℝ)^k*(k:ℝ)^s)
  have he (b : ℕ) (hb : 2^k≤b) (hb' : b<2^(k+1)) :
      prefixWeight E (4^(b+1)) ≤ prefixWeight E (4^b)+p := by
    apply le_trans (grouped_prefix hk (h b hb))
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tilt_sqrt hk hb hb') (by positivity)) (by positivity))
  apply le_trans (step_interval (f := fun b => prefixWeight E (4^b))
    (Nat.pow_le_pow_right (by decide) (by omega)) (by unfold p;positivity) he)
  apply add_le_add le_rfl
  unfold p
  push_cast
  rw [pow_succ,Real.rpow_sub (by positivity),Real.sqrt_eq_rpow]
  exact le_of_eq (by field_simp;ring)

theorem WindowRate.summable {E : ℕ → Prop} {s : ℝ} (h : WindowRate E s) (hs : 3/2<s) :
    Summable (weightedReciprocal E) := by
  obtain ⟨C,K,hC⟩ := h
  let f := fun k : ℕ => 1/(k:ℝ)^(s-1/2)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hp (i) : 0≤f i := by unfold f;positivity
  have aux (n : ℕ) : levelSeries E (K+1+n) ≤ levelSeries E (K+1)+
      64*C*(∑ k ∈ range (K+1+n), f k) := by
    induction n with
    | zero =>
      rw [Nat.add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg (fun i _ => hp i)))
    | succ n ih =>
      rw [← Nat.add_assoc,sum_range_succ,mul_add,← add_assoc]
      apply le_trans (levelSeries_step (by omega) (hC _ (by omega)))
      exact add_le_add ih le_rfl
  apply summable_of_sum_range_le (weighted_nonneg E)
    (c := levelSeries E (K+1)+64*C*∑' k, f k)
  intro n
  have hn : n≤2^(4^(2^(K+1+n))) := by
    have h₁ : n≤2^(K+1+n) := le_trans (by omega : n≤K+1+n) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact le_trans (below_cut n).le (weightCut_mono h₁)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun i _ _ => weighted_nonneg E i)) (le_trans (aux n) ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum _ (fun i _ => hp i)) (by positivity))

end Collatz
