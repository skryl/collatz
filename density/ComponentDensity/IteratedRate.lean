import ComponentDensity.GroupSeries

/-!
# A smaller sufficient saving

Put L = log₂ X. The denominator sqrt(L) log₂(L) log₂(log₂(L))^s
is sufficient when s>3/2. The simpler sqrt(L) log₂(L)^q
also works for every real q>1.
-/
namespace Collatz
open Filter

def IteratedRate (E : ℕ → Prop) (s : ℝ) : Prop :=
  ∃ C N : ℕ, ∀ X : ℕ, N≤X →
    let L := Real.logb 2 X
    Real.sqrt L * Real.logb 2 L * Real.logb 2 (Real.logb 2 L)^s * tally E 0 X ≤ (C:ℝ)*X

def DoubleRate (E : ℕ → Prop) (q : ℝ) : Prop :=
  ∃ C N : ℕ, ∀ X : ℕ, N≤X →
    let L := Real.logb 2 X
    Real.sqrt L * Real.logb 2 L ^ q * tally E 0 X ≤ (C:ℝ)*X

private theorem log_window {k b j : ℕ} (hb : 2^k≤b) (hj : 4^b≤j) :
    (2:ℝ)^b ≤ Real.sqrt j ∧ (2:ℝ)^k ≤ Real.logb 2 j ∧
    (k:ℝ) ≤ Real.logb 2 (Real.logb 2 j) ∧ k≤2^j := by
  have h₁ : (2:ℝ)^b≤Real.sqrt j := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,mul_comm,pow_mul]
    norm_num
    exact_mod_cast hj
  have h₂ : 2^b≤j := le_trans (Nat.pow_le_pow_left (by decide) _) hj
  have h₃ : (2:ℝ)^k ≤ Real.logb 2 j := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<2^b) (by exact_mod_cast h₂ : (2:ℝ)^b≤j)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
    exact le_trans (by exact_mod_cast hb : (2:ℝ)^k≤b) h
  have h₄ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h₃
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h₄
  have : k<2^k := Nat.lt_two_pow_self
  have : b<2^b := Nat.lt_two_pow_self
  have : j<2^j := Nat.lt_two_pow_self
  exact ⟨h₁,h₃,h₄,by omega⟩

theorem IteratedRate.window {E : ℕ → Prop} {s : ℝ} (h : IteratedRate E s) (hs : 0≤s) :
    WindowRate E s := by
  obtain ⟨C,N,hC⟩ := h
  refine ⟨C,N,fun k hk b hb j hj => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := log_window hb hj
  have hu := hC (2^j) (le_trans hk h₄)
  dsimp only at hu
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hu
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (Real.rpow_le_rpow (by positivity) h₃ hs) (by positivity)
    (mul_nonneg (by positivity) (le_trans (by positivity) h₂))

private theorem exponential_room {q : ℝ} (hq : 1<q) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → (2:ℝ)^k*(k:ℝ)^(2:ℝ)≤((2:ℝ)^k)^q := by
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (sub_pos.mpr hq)
  have he := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by positivity : (0:ℝ)≤(2^(q-1))⁻¹) (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.mp he).2 1 (by norm_num))
  refine ⟨K,fun k hk => ?_⟩
  have h := (hK k hk).le
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at h
  rw [Real.rpow_two,← Real.rpow_natCast_mul (by norm_num),
    show (k:ℝ)*q=k+(q-1)*k by ring,Real.rpow_add (by norm_num),
    Real.rpow_natCast,Real.rpow_mul_natCast (by norm_num)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem DoubleRate.window {E : ℕ → Prop} {q : ℝ} (h : DoubleRate E q) (hq : 1<q) :
    WindowRate E 2 := by
  obtain ⟨C,N,hC⟩ := h
  obtain ⟨K,hK⟩ := exponential_room hq
  refine ⟨C,N+K,fun k hk b hb j hj => ?_⟩
  obtain ⟨h₁,h₂,_,h₄⟩ := log_window hb hj
  have hu := hC (2^j) (by omega)
  dsimp only at hu
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hu
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul h₁ (le_trans (hK k (by omega))
    (Real.rpow_le_rpow (by positivity) h₂ (by linarith))) (by positivity) (by positivity)

theorem IteratedRate.weighted {E : ℕ → Prop} {s : ℝ} (h : IteratedRate E s) (hs : 3/2<s) :
    WeightedFinite E :=
  weightedFinite_of_summable ((h.window (by linarith)).summable hs)

theorem DoubleRate.weighted {E : ℕ → Prop} {s : ℝ} (h : DoubleRate E s) (hs : 1<s) :
    WeightedFinite E :=
  weightedFinite_of_summable ((h.window hs).summable (by norm_num))

end Collatz
