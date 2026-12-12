import Collatz.PowerCubic

/-!
# A fixed multiplier at a positive fraction of the quadratic list size
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- Dividing the largest probe index by any quantity tending to infinity
gives the fixed multiplier 2^m. -/
theorem trimmed_iff {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
      2^m * tally k (List.range (m^2/u m+1)) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  apply small_list_iff (J := fun m => m^2/u m)
  have ht : Tendsto (fun m : ℕ => (1:ℝ)/(u m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hu)
  unfold Scale
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hu.eventually (eventually_gt_atTop (0:ℕ)),eventually_gt_atTop (0:ℕ)]
    with m hm hp
  apply (div_le_div_iff₀ (by positivity) (show (0:ℝ) < u m by positivity)).mpr
  rw [one_mul]
  exact_mod_cast Nat.div_mul_le_self (m^2) (u m)

private theorem divided {D : ℕ} (hD : 0 < D) :
    Scale (fun m => m^2/D) (1/(D:ℝ)) := by
  have h₁ := tendsto_const_nhds (x := 1/(D:ℝ)) (f := (atTop : Filter ℕ))
  have h₂ := fixed_scale 1
  unfold Scale at *
  have h₃ := h₁.sub h₂
  rw [sub_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ h₁ ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [sub_le_iff_le_add,← add_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (m^2/D))).le
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast Nat.div_mul_le_self (m^2) D

/-- A constant fraction suffices once the divisor squared exceeds
0.00322984 times the coefficient in the quadratic bound. -/
theorem cutoff_iff {Q R D : ℕ} (hl : ListLower Q R)
    (hD : 0 < D) (hc : 322984*R < 100000000 * D^2) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
      2^m * tally k (List.range (m^2/D+1)) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  obtain ⟨κ,hκ₀,_,he,_⟩ := worst_endpoint
  have hκ : 1 < κ := lt_trans (by norm_num : (1:ℝ)<8/5) hκ₀
  have hj : Tendsto (fun m : ℕ => m^2/D) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n*D)] with m hm
    exact (Nat.le_div_iff_mul_le hD).mpr (hm.trans (Nat.le_self_pow (by decide) _))
  have hw := width_scale hκ he (divided hD) hj (fixed_scale 0)
  have hu : (R:ℝ)*((κ-Clock.alpha)*(1/D)+0)^2 < 1 := by
    obtain ⟨h₁,h₂⟩ := cost_bounds hκ he
    have hR : (322984:ℝ)*R < 100000000 * (D:ℝ)^2 := by exact_mod_cast hc
    have hb : (κ-Clock.alpha)^2 < 0.00322984 := by nlinarith
    rw [add_zero,← mul_div_assoc,mul_one,div_pow,← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hR, mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg R)]
  have hr := rate_iff (p := id) (J := fun m => m^2/D) (h := fun _ => 0)
    (s := fun m b => (List.range (m^2/D+1)).map fun j => unit j b) hl
    (fun m => by
      rw [pow_zero]
      exact plain_admissible fun _ hj => Nat.le_of_lt_succ (List.mem_range.mp hj))
    (by simp) hw hu (Eventually.of_forall fun _ => by simp)
  simpa only [failures_map,id_eq] using hr

theorem some_cutoff :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D ≥ D₀,
      (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
        2^m * tally k (List.range (m^2/D+1)) (2^(m^3)) < 2^(m^3)) ↔
      ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 := by
  obtain ⟨Q,R,_,hR,hl⟩ := list_constants
  refine ⟨R,hR,?_⟩
  intro D hD
  apply cutoff_iff hl (hR.trans_le hD)
  have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) D
  omega

end Collatz.PowerList
