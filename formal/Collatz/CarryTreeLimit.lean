import Collatz.CarryTreePlace

/-!
# Families of long common first visits

For every sufficiently large X and every ternary unit class in the
specified modulus, construct 2^d distinct odd visitors in (X/2,X].
Both first-visit clocks are common to all classes and all these visitors.
The two limit coefficients permit positive polynomial multiplicities.
-/

namespace Collatz.Carry
open Clock Filter
open scoped Topology

namespace Tree

theorem compose {y : ℕ → ℕ} {f : ℕ → ℝ} {b c : ℝ} (hb : 0 < b)
    (hy : Tendsto (fun X : ℕ => Real.log (y X)/Real.log X) atTop (𝓝 b))
    (hf : Tendsto (fun X : ℕ => f X/Real.log X) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => f (y X)/Real.log X) atTop (𝓝 (c*b)) := by
  have ht := ratio_top hb hy
  refine ((hf.comp ht).mul hy).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with X hX
  exact div_mul_div_cancel₀ (Real.log_pos (by exact_mod_cast hX : (1:ℝ) < y X)).ne'

theorem add {f g : ℕ → ℕ} {a b : ℝ}
    (hf : Tendsto (fun X : ℕ => (f X:ℝ)/Real.log X) atTop (𝓝 a))
    (hg : Tendsto (fun X : ℕ => (g X:ℝ)/Real.log X) atTop (𝓝 b)) :
    Tendsto (fun X : ℕ => (↑(f X + g X:ℕ):ℝ)/Real.log X) atTop (𝓝 (a+b)) :=
  (hf.add hg).congr fun X => by rw [Nat.cast_add,add_div]

theorem bounded {f g : ℕ → ℕ} {a : ℝ} (k : ℕ)
    (hf : Tendsto (fun X : ℕ => (f X:ℝ)/Real.log X) atTop (𝓝 a))
    (h : ∀ᶠ X : ℕ in atTop, f X ≤ g X ∧ g X ≤ f X + k) :
    Tendsto (fun X : ℕ => (g X:ℝ)/Real.log X) atTop (𝓝 a) := by
  have hh := Tree.add (g := fun _ => k) hf (scale_zero k)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hh ?_ ?_
  · filter_upwards [h,Tree.log_top.eventually (eventually_ge_atTop 0)] with X hx hp
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx.1) hp
  · filter_upwards [h,Tree.log_top.eventually (eventually_ge_atTop 0)] with X hx hp
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx.2) hp

end Tree

/-- The multiplicity parameter is d, the terminal precision is g.
Both clock limits are attained simultaneously. -/
theorem common_clocks {κ a : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (ha : κ ≤ a) (d g : ℕ → ℕ) (hg : ∀ X, 0 < g X) {δ ρ : ℝ}
    (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ))
    (hr : Tendsto (fun X : ℕ => (3:ℝ)^g X/Real.log X) atTop (𝓝 ρ))
    (hs : 6*(δ+ρ)*Real.log 2 < 1) :
    ∃ u v : ℕ → ℕ,
      (∀ᶠ X : ℕ in atTop, Abundant X (d X) (g X) (u X) (v X)) ∧
      Tendsto (fun X : ℕ => (u X:ℝ)/Real.log X) atTop
        (𝓝 (a/(a*Real.log 2-Real.log 3)*Tree.exponent δ ρ + 6*(δ+ρ))) ∧
      Tendsto (fun X : ℕ => (v X:ℝ)/Real.log X) atTop
        (𝓝 ((a+1)/(a*Real.log 2-Real.log 3)*Tree.exponent δ ρ + 6*(δ+ρ) + δ)) := by
  have hδ : 0 ≤ δ := ge_of_tendsto hd (by
    filter_upwards [Tree.log_top.eventually (eventually_ge_atTop 0)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX)
  have hp := Tree.exponent_pos hs hδ
  have hy := Tree.start_limit hd hr hp
  obtain ⟨w,hw,hL,hT,hC⟩ := slow_selection hκ he ha
  let x (X : ℕ) := w (Tree.start d g X)
  have hx : Tendsto (fun X : ℕ => Real.log (x X)/Real.log X) atTop (𝓝 (Tree.exponent δ ρ)) := by
    have h := Tree.compose hp hy (f := fun n => Real.log (w n)) hL
    rwa [one_mul] at h
  have h₀ : ∀ᶠ X : ℕ in atTop, x X ≤ Tree.start d g X ∧ x X % 3 ≠ 0 ∧ x X%2 = 1 ∧
      ReachesTarget 1 (x X) := by
    filter_upwards [(Tree.ratio_top hp hy).eventually (eventually_ge_atTop 5)] with X hX
    obtain ⟨_,hu,ho,hm,ht⟩ := hw _ hX
    exact ⟨hu,hm,ho,ht⟩
  have h₁ := Tree.compose hp hy (f := fun i => shortcutVisit 1 (w i)) hT
  have h₂ := Tree.compose hp hy (f := fun i => visit 1 (w i)) hC
  have h₃ := Tree.spend_limit hd hr hp hx (h₀.mono fun _ h => h.1)
  obtain ⟨u,v,h⟩ := Tree.place hd hg hs hp hx h₀
  refine ⟨u,v,h.mono fun _ h => h.1, ?_, ?_⟩
  · exact Tree.bounded (f := fun X => shortcutVisit 1 (x X)+Tree.spend d x X) 2
      (Tree.add (f := fun X => shortcutVisit 1 (x X)) h₁ h₃)
      (h.mono fun _ h' => ⟨h'.2.1,h'.2.2.1⟩)
  · exact Tree.bounded (f := fun X => visit 1 (x X)+Tree.spend d x X+d X) 5
      (Tree.add (f := fun X => visit 1 (x X) + Tree.spend d x X)
        (Tree.add (f := fun X => visit 1 (x X)) h₂ h₃) hd) (h.mono fun _ h' => h'.2.2.2)

/-- For every subpower multiplicity and every modulus o(log X), both
normalized times can reach the original limiting coefficients. -/
theorem many_slow_octaves {κ a : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (ha : κ ≤ a) (d g : ℕ → ℕ) (hg : ∀ X, 0 < g X)
    (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 0))
    (hr : Tendsto (fun X : ℕ => (3:ℝ)^g X/Real.log X) atTop (𝓝 0)) :
    ∃ u v : ℕ → ℕ,
      (∀ᶠ X : ℕ in atTop, Abundant X (d X) (g X) (u X) (v X)) ∧
      Tendsto (fun X : ℕ => (u X:ℝ)/Real.log X) atTop (𝓝 (a/(a*Real.log 2-Real.log 3))) ∧
      Tendsto (fun X : ℕ => (v X:ℝ)/Real.log X) atTop (𝓝 ((a+1)/(a*Real.log 2-Real.log 3))) := by
  simpa only [Tree.exponent,add_zero,zero_mul,mul_zero,mul_one,sub_zero] using
    common_clocks hκ he ha d g hg hd hr (by norm_num)

end Collatz.Carry
