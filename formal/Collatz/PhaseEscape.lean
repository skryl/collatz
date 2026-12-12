import Collatz.PhaseFiniteLaw
import Collatz.PhaseOrbit
import Collatz.PhaseNear

/-!
# The total atomic mass is exactly the density of eventual periodicity

The shortcut dynamics need not have finitely many components.
The argument first restricts to a finite set of periodic targets
and then uses a common density estimate to remove that restriction.
-/

namespace Collatz.Phase

open Filter Finset Topology Mean Clock Function
open scoped Classical

private theorem ends_lower {p : ℝ} (hp : HasDensity Ends p) : totalMass ≤ p := by
  refine le_of_tendsto mass_summable.hasSum.tendsto_sum_nat (Eventually.of_forall ?_)
  intro B
  let S := (range B).filter (fun y => y ∈ periodicPts shortcut)
  have hs : ∑ y ∈ range B, mass y = ∑ y ∈ S, mass y := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hy'
    exact mass_eq_zero (fun he => hy' (mem_filter.mpr ⟨hy,he⟩))
  have hl := default_profile.finite S
  rw [mul_one] at hl
  rw [hs]
  apply le_of_tendsto_of_tendsto hl hp (Eventually.of_forall ?_)
  intro N
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono ?_)) (Nat.cast_nonneg _)
  intro n _ _ hn
  exact ⟨5*bits N,(mem_filter.mp hn).2⟩

private theorem near_upper (B : ℕ) {p : ℝ} (hp : HasDensity (Near B) p) :
    p ≤ totalMass := by
  obtain ⟨S,hr⟩ := near_finite B
  have hh := (default_profile.finite S).add hr
  rw [mul_one,add_zero] at hh
  refine le_trans ?_ (mass_summable.sum_le_tsum S (fun y _ => mass_nonneg y))
  apply le_of_tendsto_of_tendsto hp hh (Eventually.of_forall ?_)
  intro N
  dsimp only
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine le_trans (count_mono ?_) (count_or_le _ _ _)
  intro n _ _ hn
  exact if h : shortcut^[5*bits N] n ∈ S then Or.inl h else Or.inr ⟨hn,h⟩

theorem total_density : HasDensity Ends totalMass := by
  obtain ⟨p,hp,v,hv,hl⟩ := end_mass
  have hh : p = totalMass := le_antisymm (le_of_tendsto hl
    (Eventually.of_forall fun B => near_upper B (hv B))) (ends_lower hp)
  exact hh ▸ hp

theorem escape_density : HasDensity (fun n => ¬ Ends n) (1-totalMass) :=
  total_density.compl

theorem no_escape_iff : totalMass = 1 ↔ ∀ n : ℕ, 0 < n → Ends n :=
  ends_iff total_density

theorem late_tight {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (he : ∀ n : ℕ, 0 < n → Ends n) {B : ℕ → ℕ} (hb : Tendsto B atTop atTop) :
    Bias.Rare (fun N n => B N ≤ shortcut^[k N] n) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall
    (fun _ => hx.trans_le (by positivity)),fun x hx => ?_⟩
  exact (late_profile hk).moving_upper hb (by simpa [no_escape_iff.mpr he] using hx)

end Collatz.Phase
