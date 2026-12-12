import Collatz.PhaseEscape

/-!
# Moving cutoffs and tightness of late endpoints
-/

namespace Collatz.Phase

open Filter Topology Finset Clock

/-- For sufficiently slowly increasing state cutoffs the moving upper
bound on the fraction of high endpoints is attained. -/
theorem Profile.slow_tail {k : ℕ → ℕ} {G : ℝ} (hg : Profile k G) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
      Tendsto (fun N => (count (fun n => B N ≤ shortcut^[k N] n) N : ℝ)/N)
        atTop (𝓝 (1-totalMass*G)) := by
  let T (b N : ℕ) := (count (fun n => b ≤ shortcut^[k N] n) N : ℝ)/N
  have hs (b : ℕ) : ∃ A : ℕ, ∀ N ≥ A,
      1-totalMass*G-1/((b:ℝ)+1) < T b N := by
    apply eventually_atTop.mp
    apply (hg.tail b).eventually_const_lt
    have hm : ∑ y ∈ range b, mass y ≤ totalMass :=
      mass_summable.sum_le_tsum _ (fun y _ => mass_nonneg y)
    exact lt_of_lt_of_le (sub_lt_self _ (by positivity))
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hm hg.pos.le) _)
  choose A ha using hs
  let B (N : ℕ) := Nat.findGreatest (fun b => A b ≤ N) N
  have hb : Tendsto B atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (A b)] with N hn hx
    exact Nat.le_findGreatest hn hx
  refine ⟨B,hb,tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => hg.moving_upper hb hx⟩⟩
  have h₀ : Tendsto (fun N => 1/((B N : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop.comp hb))
  have hl := (tendsto_const_nhds (x := 1-totalMass*G)).sub h₀
  rw [sub_zero] at hl
  filter_upwards [hl.eventually_const_lt hx, eventually_ge_atTop (A 0)] with N hn hN
  exact hn.trans (ha (B N) N (Nat.findGreatest_spec (P := fun b => A b ≤ N) (Nat.zero_le N) hN))

theorem tight_iff {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop →
      Bias.Rare (fun N n => B N ≤ shortcut^[k N] n)) ↔ ∀ n : ℕ, 0 < n → Ends n := by
  refine ⟨fun h => ?_,fun he _ hb => late_tight hk he hb⟩
  obtain ⟨B,hb,ht⟩ := (late_profile hk).slow_tail
  have hm := tendsto_nhds_unique ht (h B hb)
  rw [mul_one, sub_eq_zero] at hm
  exact no_escape_iff.mp hm.symm

end Collatz.Phase
