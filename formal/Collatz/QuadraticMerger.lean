import Collatz.RepeatedTrials

/-!
# A quadratic lower bound for the probability of merging a whole window
-/

namespace Collatz.Block

noncomputable def load (P b : ℕ) (S : Family) : ℝ :=
  weight S + 4*((b:ℝ)+P)*size S

theorem load_work (P b : ℕ) (S : Family) :
    ((work P b (gap S) S.card : ℕ) : ℝ) + minMass S = load P b S := by
  unfold work load weight size
  push_cast
  rw [gap_cast]
  ring

/-- Only the first moment of the combined load is needed. -/
private theorem average_trials {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) {P b r : ℕ}
    (h : ∀ S : Family, load P b S ≤ L → p ≤ fair advance r fused S)
    (t : ℕ) (S : Family) (he : fair advance t (load P b) S ≤ L/2) :
    p/2 ≤ fair advance (t+r) fused S := by
  have hl (U : Family) : p * (1 - (1/L)*load P b U) ≤ fair advance r fused U := by
    by_cases hh : load P b U ≤ L
    · apply le_trans _ (h U hh)
      apply mul_le_of_le_one_right hp
      rw [← load_work]
      have := minMass_nonneg U
      exact sub_le_self _ (by positivity)
    · have hf : 1 ≤ (1/L)*load P b U := by
        rw [one_div, le_inv_mul_iff₀ hL, mul_one]
        exact (not_le.mp hh).le
      exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hf)).trans (fused_fair_nonneg _ _)
  have hv := fair_mono advance t hl S
  rw [fair_mul_left, fair_sub_fun, fair_const, fair_mul_left, ← fair_add] at hv
  have hhalf : (1/L)*fair advance t (load P b) S ≤ 1/2 := by
    rw [one_div, inv_mul_le_iff₀ hL]
    linarith only [he]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hhalf hp]) hv

def prepare (P b : ℕ) : ℕ := 65 * (128^4 * (64 * P^2)) + (b+P)^2

theorem load_bound :
    ∃ H : ℕ, 0 < H ∧ ∀ P b D : ℕ, 0 < P → b ≤ P^2 → D ≤ 2^(P^2) →
      fair advance (prepare P b) (load P b) (initial D 1) ≤ (H:ℝ)*P^2/2 := by
  obtain ⟨C,hC,hs⟩ := stage_bounds
  obtain ⟨H,hH⟩ := exists_nat_gt (10*C+16)
  have hp : 0 < (H:ℝ) := by linarith
  refine ⟨H, by exact_mod_cast hp, ?_⟩
  intro P b D hP hb hd
  obtain ⟨h₁,h₂⟩ := hs P hP D hd ((b+P)^2) (by positivity)
  change Real.sqrt (((b+P)^2:ℕ):ℝ)*(fair advance (prepare P b) size (initial D 1)-1)
    ≤ C*(P:ℝ)^2 at h₁
  push_cast at h₁
  rw [Real.sqrt_sq (by positivity)] at h₁
  change fair advance (prepare P b) weight (initial D 1) ≤ C*(P:ℝ)^2 at h₂
  have hh : (b:ℝ)+P ≤ 2*(P:ℝ)^2 := by
    exact_mod_cast (show b+P ≤ 2*P^2 by have := Nat.le_self_pow (by decide : 2 ≠ 0) P; omega)
  unfold load
  rw [fair_add_fun, fair_mul_left]
  linarith only [hh, h₁, h₂, mul_le_mul_of_nonneg_right hH.le (sq_nonneg (P:ℝ))]

def price (H : ℕ) : ℕ := 65 * (128^4 * 64) + 4 + 512*(1+H)

theorem times_fit {P b H : ℕ} (hb : 128 ≤ b) (hb' : b ≤ P^2) :
    prepare P b + 512*b*(b+H*P^2) ≤ price H*b*P^2 := by
  have h₁ : b^2 ≤ b*P^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hb'
  have h₂ : P^2 ≤ b*P^2 := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : (b+P)^2 ≤ 4*(b*P^2) := by nlinarith [sq_nonneg ((P:ℤ)-b)]
  have h₄ := Nat.mul_le_mul_left (65*(128^4*64)) h₂
  unfold price prepare
  linarith only [h₁,h₃,h₄]

theorem rounds_fit {P b H : ℕ} (hb : 128 ≤ b) :
    H*P^2 ≤ H*(1+P^2/b)*b := by
  rw [mul_assoc H]
  apply Nat.mul_le_mul_left
  have hu := Nat.div_add_mod (P^2) b
  have hr := Nat.mod_lt (P^2) (show 0 < b by omega)
  rw [add_mul, one_mul, Nat.mul_comm (P^2 / b)]
  omega

private theorem count_from_average {N D r a : ℕ} (ha : 1+4*r ≤ a)
    (h : (1/16:ℝ)^r/2 ≤ fair advance N fused (initial D 1)) :
    2^N ≤ 2^a * count (BalancedMerger N D) (2^N) := by
  have hpow : (1/16:ℝ)^r/2 = 1 / (2:ℝ)^(1+4*r) := by
    rw [pow_add, pow_one, pow_mul, one_div, inv_pow]
    rw [show (16:ℝ) = 2^4 by norm_num, one_div, mul_inv]
    ring
  rw [hpow] at h
  have hh := (div_le_iff₀' (by positivity)).mp h
  have hc := hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) ha) (fused_fair_nonneg _ _))
  have ht := mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℝ)^N by positivity)
  rw [one_mul, mul_assoc, fair_fused_initial_mul] at ht
  exact_mod_cast ht

/-- Given b bits of time per bit of log-width, the base-two logarithmic
loss is at most a constant times one plus the log-width divided by b. -/
theorem quadratic_merger :
    ∃ C P₀ : ℕ, 0 < C ∧ ∀ P ≥ P₀, ∀ b : ℕ, 128 ≤ b → b ≤ P^2 →
      ∀ D N : ℕ, D ≤ 2^(P^2) → C*b*P^2 ≤ N →
        2^N ≤ 2^(C*(1+P^2/b)) * count (BalancedMerger N D) (2^N) := by
  obtain ⟨P₀,hs⟩ := repeated_trials
  obtain ⟨H,hH,he⟩ := load_bound
  let C := max (price H) (1+4*H)
  have hc : 1+4*H ≤ C := le_max_right ..
  refine ⟨C, max H P₀, by omega, ?_⟩
  intro P hP b hb hb' D N hD hN
  have hp : 0 < P := by omega
  have hload := he P b D hp hb' hD
  let r := H*(1+P^2/b)
  let n := 512*b*(b+H*P^2)
  have hi (S : Family) (hl : load P b S ≤ (H:ℝ)*P^2) :
      (1/16:ℝ)^r ≤ fair advance n fused S := by
    rw [← load_work] at hl
    have hw : work P b (gap S) S.card ≤ H*P^2 := by
      exact_mod_cast (le_trans (le_add_of_nonneg_right (minMass_nonneg _)) hl)
    have h₁ : H*P^2 ≤ P^3 := by
      rw [pow_succ' P 2]
      exact Nat.mul_le_mul_right _ (by omega)
    apply hs P (by omega) b hb hb' r n S (hw.trans h₁) (hw.trans (rounds_fit hb))
    · exact (duration_le _ _ _ _).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _))
    · have hu : minMass S ≤ (H:ℝ)*P^2 := (le_add_of_nonneg_left (by positivity)).trans hl
      have h₂ := h₁.trans (Nat.pow_le_pow_right hp (by decide : 3 ≤ 12))
      exact hu.trans (by exact_mod_cast h₂)
  have ht : prepare P b+n ≤ N :=
    (times_fit (H:=H) hb hb').trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show price H ≤ C from le_max_left ..))).trans hN)
  have hr : 1+4*r ≤ C*(1+P^2/b) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hc)
    unfold r
    nlinarith [Nat.zero_le (P^2/b)]
  apply count_from_average hr
  exact (average_trials (by positivity) (by positivity) hi _ _ hload).trans
    (fair_fused_mono ht _)

end Collatz.Block
