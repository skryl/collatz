import Collatz.PowerPenalty

/-!
# Cubic samples and the coefficient in a power-list miss bound
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- Base-two logarithm of the transfer width divided by the square of
the cubic parameter. -/
def Scale (w : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (w m:ℝ) / (m:ℝ)^2) atTop (𝓝 a)

theorem Scale.add {w u : ℕ → ℕ} {a b : ℝ} (hw : Scale w a) (hu : Scale u b) :
    Scale (fun m => w m + u m) (a+b) := by
  unfold Scale at *
  simpa only [Nat.cast_add,add_div] using hw.add hu

theorem fixed_scale (c : ℕ) : Scale (fun _ => c) 0 := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)^2) atTop atTop :=
    tendsto_atTop_mono (fun m => by exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) m)
      tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop h

/-- This identity covers sublists, enlarged bands, and varying depth cutoffs. -/
theorem width_scale {κ a b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    {J h : ℕ → ℕ} (hJ : Scale J a) (hj : Tendsto J atTop atTop)
    (hh : Scale h b) :
    Scale (fun m => widthBits (J m) (h m)) ((κ - Clock.alpha)*a + b) := by
  have hc : Scale (fun m => extra (J m)) ((κ - Clock.alpha)*a) := by
    unfold Scale at *
    apply (((extra_limit hκ he).comp hj).mul hJ).congr'
    filter_upwards [hj.eventually (eventually_gt_atTop (0:ℕ))] with m hm
    dsimp only [Function.comp_apply]
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity : (J m:ℝ) ≠ 0)]
  simpa only [add_zero,widthBits] using (hc.add hh).add (fixed_scale 3)

/-- The subquadratic case does not require J to tend to infinity. -/
theorem small_scale {J h : ℕ → ℕ} (hJ : Scale J 0) (hh : Scale h 0) :
    Scale (fun m => widthBits (J m) (h m)) 0 := by
  have hc : Scale (fun m => extra (J m)) 0 := by
    unfold Scale at *
    have hu := hJ.const_mul 4
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun m => by positivity) ?_
    intro m
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast extra_le_four (J m)) (by positivity)
  simpa only [add_zero,widthBits] using (hc.add hh).add (fixed_scale 3)

theorem full_scale {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    Scale (fun m => widthBits (m^2) 0) (κ - Clock.alpha) := by
  have hj : Tendsto (fun m : ℕ => m^2) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) m) tendsto_id
  have hs : Scale (fun m : ℕ => m^2) 1 := by
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Nat.cast_pow,div_self (by positivity)]
  simpa only [mul_one,add_zero] using width_scale hκ he hs hj (fixed_scale 0)

theorem Scale.charges {a b : ℝ} {w : ℕ → ℕ} (hw : Scale w a)
    (Q R d : ℕ) (hb : (R:ℝ)*a^2 < b) :
    ∀ᶠ m : ℕ in atTop, Q*w m ≤ m^3 ∧
      ∀ p : ℕ, b*m ≤ p → d+R*(1+(w m)^2/m^3) ≤ p := by
  unfold Scale at hw
  have hv : Tendsto (fun m : ℕ => (Q:ℝ)*((w m:ℝ)/(m:ℝ)^2)/m) atTop (𝓝 0) :=
    (hw.const_mul _).div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => ((d:ℝ)+R)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc := ht.add ((hw.pow 2).const_mul (R:ℝ))
  rw [zero_add] at hc
  filter_upwards [eventually_gt_atTop (0:ℕ),hv.eventually (gt_mem_nhds zero_lt_one),
    hc.eventually (gt_mem_nhds hb)] with m hm hq hcost
  have hpos : (0:ℝ) < m := by positivity
  constructor
  · have h : (Q:ℝ)*w m ≤ (m:ℝ)^3 := by
      change (Q:ℝ)*((w m:ℝ)/m^2)/m < 1 at hq
      field_simp at hq
      nlinarith only [hq]
    exact_mod_cast h
  · intro p hp
    have h₁ : (((w m)^2/m^3:ℕ):ℝ) * (m:ℝ)^3 ≤ (w m:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self ((w m)^2) (m^3)
    have h₂ : (((w m)^2/m^3:ℕ):ℝ) / m ≤ ((w m:ℝ)/(m:ℝ)^2)^2 := by
      field_simp
      nlinarith only [h₁]
    change ((d:ℝ)+R)/m + (R:ℝ)*((w m:ℝ)/(m:ℝ)^2)^2 < b at hcost
    have hu : ((d:ℝ)+R*(1+(((w m)^2/m^3:ℕ):ℝ)))/m < b := by
      rw [mul_add,mul_one,← add_assoc,add_div,mul_div_assoc]
      exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg R)))
        hcost
    exact_mod_cast ((div_lt_iff₀ hpos).mp hu).le.trans hp

/-- Uniform in the ordinary deadline and the choice of sublist at every anchor. -/
theorem ListLower.cubic {Q R : ℕ} (hl : ListLower Q R) (hf : ¬Conjecture)
    {a b : ℝ} {J h : ℕ → ℕ}
    (hs : Scale (fun m => widthBits (J m) (h m)) a) (hb : (R:ℝ)*a^2 < b) :
    ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, b*m ≤ p →
      ∀ s, Admissible (J m) (2^h m) s → ∀ k : ℕ,
        2^(m^3) ≤ 2^p * failures k s (2^(m^3)) := by
  obtain ⟨d,N,hd⟩ := hl.exponent hf
  filter_upwards [eventually_ge_atTop N,hs.charges Q R d hb] with m hm hc
  intro p hp
  exact hd (m^3) (hm.trans (Nat.le_self_pow (by decide) _)) _ _ hc.1 _ (hc.2 p hp)

end Collatz.PowerList
