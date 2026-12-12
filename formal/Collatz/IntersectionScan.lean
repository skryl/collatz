import Collatz.IntersectionLimit
import Collatz.ClockDeadline
import Collatz.PhaseJointGap

/-!
# A finite meeting scan with separate integer horizons
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

open Phase Branch

variable {a : ℕ → ℝ} {f g : ℕ → ℕ}

/-- Floors of 4.82 or 7.23 steps per bit. Neither bound assumes convergence. -/
noncomputable def horizon (f : ℕ → ℕ) : ℕ → ℕ :=
  if f = shortcut then hundredths 482 else hundredths 723

@[simp] theorem horizon_T : horizon shortcut = hundredths 482 := by simp [horizon]

@[simp] theorem horizon_C : horizon collatz = hundredths 723 := by
  have hn : collatz ≠ shortcut := by
    intro h
    exact absurd (congrFun h 1) (by decide)
  simp [horizon,hn]

theorem enough (hf : Allowed f) : Tendsto (cutoff 1 (cost f) (horizon f)) atTop atTop := by
  rcases hf with rfl|rfl
  · rw [cost_T,horizon_T]
    exact threshold_atTop _ (by exact_mod_cast rate_upper.2.1 : rate 1 0 < (482:ℕ)/(100:ℝ))
      (ratio_hundredths _)
  rw [cost_C,horizon_C]
  exact threshold_atTop _ (by exact_mod_cast rate_upper.1 : rate 1 1 < (723:ℕ)/(100:ℝ))
    (ratio_hundredths _)

theorem late (hf : Allowed f) (hg : Allowed g)
    (hd : ∀ z, HasDensity (Component z) (a z)) (hs : HasSum a 1)
    {k l : ℕ → ℕ} (hk : Tendsto (cutoff 1 (cost f) k) atTop atTop)
    (hl : Tendsto (cutoff 1 (cost g) l) atTop atTop) :
    Tendsto (fun N => probability f g N (k N) (l N)) atTop (𝓝 (∑' m, a m ^ 2)) := by
  simpa only [mul_one] using profile_limit hf hg hd hs (X := fun i => i) (k := k) (l := l)
    tendsto_id ((profile_late f).mpr hk) ((profile_late g).mpr hl)

theorem integer_test {F : ℕ → ℕ} {L : ℝ} (hu : L ≤ 1)
    (hl : Tendsto (fun N : ℕ => (F N:ℝ)/N^2) atTop (𝓝 L)) :
    (∀ d K : ℕ, ∃ N ≥ K, d*N^2 < (d+1)*F N) ↔ L = 1 := by
  have test {N : ℕ} (hN : 0 < N) (d : ℕ) :
      d*N^2 < (d+1)*F N ↔ (d:ℝ) < (d+1)*((F N:ℝ)/N^2) := by
    have hp : 0 < (N:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    norm_cast
  constructor
  · intro hv
    refine le_antisymm hu (le_of_not_gt ?_)
    intro h
    obtain ⟨d,hd⟩ := exists_nat_gt (L/(1-L))
    have ha : ((d:ℝ)+1)*L < d := by
      linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp hd]
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      ((hl.const_mul ((d:ℝ)+1)).eventually_lt_const ha)
    obtain ⟨N,hN,hn⟩ := hv d (K+1)
    exact (hK N (by omega)).not_ge ((test (by omega : 0 < N) d).mp hn).le
  · intro h d K
    rw [h] at hl
    obtain ⟨N,hN,hn⟩ := ((eventually_ge_atTop (K+1)).and
      ((hl.const_mul ((d:ℝ)+1)).eventually_const_lt (show (d:ℝ) < (d+1)*1 by linarith))).exists
    exact ⟨N,by omega,(test (by omega : 0 < N) d).mpr hn⟩

theorem scan_iff (hf : Allowed f) (hg : Allowed g) :
    (∀ d K : ℕ, ∃ N ≥ K, d*N^2 < (d+1)*(pairs f g (horizon f N) (horizon g N) N).card) ↔
      Conjecture := by
  obtain ⟨a,hs,_,hd,_⟩ := component_law
  have hu : (∑' m, a m ^ 2) ≤ 1 := by
    simpa using squares_le_mass (component_nonneg hd) hs
  exact (integer_test (F := fun N => (pairs f g (horizon f N) (horizon g N) N).card)
    hu (late hf hg hd hs (enough hf) (enough hg))).trans (one_iff hd hs)

end Collatz.Intersection
