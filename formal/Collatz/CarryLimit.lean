import Collatz.CarryCut
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The real endpoint of the finite inverse cost tests

The rational comparisons suffice to characterize the unique entropy
root above one. The last theorem uses only the two finite squeezing
hypotheses, allowing any implementation of the cost sequence.
-/

namespace Collatz.Carry

open Filter
open scoped Topology

/-- Entropy in nats of the positive geometric law of mean x, for x > 1. -/
noncomputable def entropy (x : ℝ) : ℝ :=
  x * Real.log x - (x-1) * Real.log (x-1)

private theorem entropy_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt entropy (Real.log x - Real.log (x-1)) x := by
  have hp : 0 < x := zero_lt_one.trans hx
  have hd := sub_pos.mpr hx
  have ha := hasDerivAt_id' x
  have hb := ha.sub_const 1
  have hh := (ha.mul (ha.log hp.ne')).sub (hb.mul (hb.log hd.ne'))
  convert hh using 1
  · rfl
  field_simp
  ring

private theorem entropy_cont : ContinuousOn entropy (Set.Ioi 1) :=
  fun _ hx => (entropy_deriv hx).continuousAt.continuousWithinAt

theorem entropy_strictMono : StrictMonoOn entropy (Set.Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) entropy_cont
  intro x hx
  rw [interior_Ioi, Set.mem_Ioi] at hx
  rw [(entropy_deriv hx).deriv]
  exact sub_pos.mpr (Real.log_lt_log (sub_pos.mpr hx) (by linarith))

private theorem log_threshold {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    Real.log ((a ^ a : ℕ) : ℝ) - Real.log (threshold a b) =
      b * (entropy (a / (b : ℝ)) - Real.log 3) := by
  have hb' : (0 : ℝ) < b := by positivity
  have ha : (b : ℝ) < a := by exact_mod_cast hba
  have ha' := hb'.trans ha
  have hd := sub_pos.mpr ha
  rw [threshold, entropy]
  push_cast [Nat.cast_sub hba.le]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_div ha'.ne' hb'.ne',
    show (a : ℝ) / b - 1 = (a - (b : ℝ)) / b by rw [sub_div, div_self hb'.ne'],
    Real.log_div hd.ne' hb'.ne']
  rw [Nat.cast_sub hba.le]
  field_simp
  ring

theorem entropy_lt_iff {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    entropy (a / (b : ℝ)) < Real.log 3 ↔ a ^ a < threshold a b := by
  have hp : (0 : ℝ) < b := by positivity
  have ha : 0 < a := by omega
  have hd := Nat.sub_pos_of_lt hba
  have ht : 0 < (threshold a b : ℝ) := by unfold threshold; positivity
  rw [← Nat.cast_lt (α := ℝ), ← Real.log_lt_log_iff (by positivity) ht,
    ← sub_neg (a := Real.log ((a ^ a : ℕ) : ℝ)), log_threshold hb hba,
    ← mul_zero (b : ℝ), mul_lt_mul_iff_right₀ hp, sub_neg]

theorem lt_entropy_iff {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    Real.log 3 < entropy (a / (b : ℝ)) ↔ threshold a b < a ^ a := by
  have hp : (0 : ℝ) < b := by positivity
  have ha : 0 < a := by omega
  have hd := Nat.sub_pos_of_lt hba
  have ht : 0 < (threshold a b : ℝ) := by unfold threshold; positivity
  rw [← Nat.cast_lt (α := ℝ), ← Real.log_lt_log_iff ht (by positivity),
    ← sub_pos (a := Real.log ((a ^ a : ℕ) : ℝ)), log_threshold hb hba,
    ← mul_zero (b : ℝ), mul_lt_mul_iff_right₀ hp, sub_pos]

/-- The lower comparison 8/5 also lies above the real growth threshold. -/
theorem root_exists :
    ∃ x : ℝ, 8 / 5 < x ∧ x < 2 ∧ entropy x = Real.log 3 := by
  have hl : entropy (8 / 5) < Real.log 3 := by
    simpa using (entropy_lt_iff (a := 8) (b := 5) (by decide) (by decide)).mpr
      (by decide)
  have hu : Real.log 3 < entropy 2 := by
    simpa using (lt_entropy_iff (a := 2) (b := 1) (by decide) (by decide)).mpr
      (by decide)
  have hc : ContinuousOn entropy (Set.Icc (8 / 5) 2) := by
    apply entropy_cont.mono
    intro z hz
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8 / 5) hz.1
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (8 : ℝ) / 5 ≤ 2) hc
    (show Real.log 3 ∈ Set.Icc (entropy (8 / 5)) (entropy 2) from ⟨hl.le, hu.le⟩)
  refine ⟨x, hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_, he⟩
  · rintro rfl
    exact hl.ne he
  · rintro rfl
    exact hu.ne he.symm

theorem root_unique : ∃! x : ℝ, 1 < x ∧ entropy x = Real.log 3 := by
  obtain ⟨x, hx, _, he⟩ := root_exists
  have hx' : 1 < x := (by norm_num : (1 : ℝ) < 8 / 5).trans hx
  exact ⟨x, ⟨hx', he⟩, fun y hy => entropy_strictMono.injOn hy.1 hx' (hy.2.trans he.symm)⟩

theorem root_growth {x : ℝ} (hx : 1 < x) (he : entropy x = Real.log 3) :
    Real.log 3 < x * Real.log 2 := by
  obtain ⟨y, hy, _, hf⟩ := root_exists
  have hy' : 1 < y := (by norm_num : (1 : ℝ) < 8 / 5).trans hy
  have hxy := entropy_strictMono.injOn hx hy' (he.trans hf.symm)
  have h : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [hxy]
  linarith only [h, mul_lt_mul_of_pos_right hy (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

private theorem rational_between {x y : ℝ} (hx : 1 ≤ x) (h : x < y) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ x < a / (b : ℝ) ∧ a / (b : ℝ) < y := by
  have hp := sub_pos.mpr h
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / (y - x))
  have hb' : (0 : ℝ) < b := lt_trans (by positivity) hb
  let a := ⌊x * b⌋₊ + 1
  have hl : x * b < a := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hba : (b : ℝ) < a := lt_of_le_of_lt (le_mul_of_one_le_left hb'.le hx) hl
  refine ⟨a, b, by exact_mod_cast hb', by exact_mod_cast hba,
    (lt_div_iff₀ hb').mpr hl, (div_lt_iff₀ hb').mpr ?_⟩
  unfold a
  rw [Nat.cast_add, Nat.cast_one]
  have hx' := zero_lt_one.trans_le hx
  linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ x * b), (div_lt_iff₀ hp).mp hb]

/-- Finite obstructions and positive block certificates suffice.
The cost m(n) may be implemented using any finite state space. -/
def FiniteTests (m : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → ∀ s : ℕ, s.choose n < 3 ^ n → s < m n) ∧
  (∀ L A : ℕ, Admissible L A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (m n : ℝ) / n ≤ A / (L : ℝ) + ε)

theorem entropy_limit {m : ℕ → ℕ} (hm : FiniteTests m)
    {x : ℝ} (hx : 1 < x) (he : entropy x = Real.log 3) :
    Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨a, b, hb, hba, hl, hu⟩ :=
      rational_between (le_max_left 1 y) (max_lt hx hy)
    have hl' := (le_max_left 1 y).trans_lt hl
    have hr : entropy (a / (b : ℝ)) < Real.log 3 :=
      (entropy_strictMono hl' hx hu).trans_eq he
    have hc := (entropy_lt_iff hb hba).mp hr
    apply eventually_atTop.mpr
    refine ⟨1, ?_⟩
    intro n hn
    have hsmall := hm.1 n hn _ (short_count hb hba hn hc.le)
    have ht := (Nat.div_lt_iff_lt_mul hb).mp hsmall
    apply ((le_max_right 1 y).trans_lt hl).trans
    exact (div_lt_div_iff₀ (by positivity : (0 : ℝ) < b)
      (by exact_mod_cast (show 0 < n from hn) : (0 : ℝ) < n)).mpr (by exact_mod_cast ht)
  · intro y hy
    obtain ⟨a, b, hb, hba, hl, hu⟩ := rational_between hx.le hy
    have hr : Real.log 3 < entropy (a / (b : ℝ)) :=
      he.symm.trans_lt (entropy_strictMono hx (hx.trans hl) hl)
    obtain ⟨L, A, hLA, hlt⟩ := admissible_of_gt hb hba ((lt_entropy_iff hb hba).mp hr)
    have hL : 0 < L := (by decide : 0 < 2).trans_le hLA.1
    have ht : A / (L : ℝ) < a / (b : ℝ) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hlt)
    apply (hm.2 L A hLA _ (sub_pos.mpr hu)).mono
    intro n hn
    exact hn.trans_lt (by linarith only [ht])

end Collatz.Carry
