import Collatz.ClockApplication
import Collatz.DeadlineCheck

/-!
# Sharper finite deadlines for critical and short windows
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Deadline Collatz.Mean

/-- A rational enclosure sufficient to round all three rates from above. -/
theorem alpha_upper : alpha < 317/200 := by
  have hl := Real.log_lt_log (by positivity : (0:ℝ)<3^200)
    (by exact_mod_cast (by decide +kernel : (3:ℕ)^200 < 2^317) : (3:ℝ)^200 < 2^317)
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  unfold alpha
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith

theorem rate_upper : rate 1 1 < 723/100 ∧ rate 1 0 < 482/100 ∧ rate 0 1 < 241/100 := by
  unfold rate
  simp only [div_lt_iff₀ drift_pos]
  unfold drift
  constructor
  · linarith [alpha_upper]
  constructor <;> linarith [alpha_upper]

/-- Integer deadline from a rate specified in hundredths of a step per bit. -/
def hundredths (p N : ℕ) : ℕ := p * bits N / 100

theorem ratio_hundredths (p : ℕ) :
    Tendsto (fun N => (hundredths p N : ℝ) / bits N) atTop (𝓝 (p/100:ℝ)) := by
  have h₀ : Tendsto (fun N => 1/(bits N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp bits_atTop)
  have ht := (tendsto_const_nhds (x := (p/100:ℝ))).sub h₀
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro N
    have hp : 0 < (bits N:ℝ) := Nat.cast_pos.mpr (bits_pos N)
    have hh : p * (bits N:ℝ) ≤ 100 * (hundredths p N:ℝ) + 100 := by
      exact_mod_cast (show p * bits N ≤ 100 * hundredths p N + 100 by
        unfold hundredths
        omega)
    change p/100 - 1/(bits N:ℝ) ≤ _
    field_simp
    linarith only [hh]
  · intro N
    have hp : 0 < (bits N:ℝ) := Nat.cast_pos.mpr (bits_pos N)
    have hh : 100 * (hundredths p N:ℝ) ≤ p * (bits N:ℝ) := by
      exact_mod_cast Nat.mul_div_le (p * bits N) 100
    field_simp
    linarith only [hh]

theorem count_hits_late (t k N : ℕ) :
    count (By k t) N + count (Late k t) N = count (ReachesTarget t) N := by
  have he : (anchors (ReachesTarget t) N).filter (By k t) = anchors (By k t) N := by
    ext n
    simp only [mem_filter, mem_anchors]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
    · rintro ⟨lo,hi,h⟩
      obtain ⟨j,hle,hj⟩ := h
      exact ⟨⟨lo,hi,j,hj⟩,j,hle,hj⟩
  have he' : (anchors (ReachesTarget t) N).filter (fun n => ¬ By k t n) =
      anchors (Late k t) N := by
    ext n
    simp only [mem_filter, mem_anchors, Late, and_assoc]
  unfold count
  rw [← he, ← he', card_filter_add_card_filter_not]

theorem late_limit (t : ℕ) (ht : 0 < t) {k : ℕ → ℕ}
    (hk : Tendsto (cutoff 1 1 k) atTop atTop) :
    Tendsto (fun N => (count (Late (k N) t) N : ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨h,_,hp,hl⟩ := ordinary_targets ht
  have hs := Tendsto.sub hp (hl.late _ hk)
  rw [sub_self] at hs
  apply hs.congr
  intro N
  change (count (ReachesTarget t) N : ℝ)/N - (count (By (k N) t) N : ℝ)/N = _
  rw [← count_hits_late t (k N), Nat.cast_add, add_div, add_sub_cancel_left]

theorem captures {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 1 k) atTop atTop) : Captures k :=
  late_limit 1 (by decide) hk

theorem captures723 : Captures (hundredths 723) :=
  captures (threshold_atTop _ (by exact_mod_cast rate_upper.1 : rate 1 1 < (723:ℕ)/ (100:ℝ))
    (ratio_hundredths 723))

theorem captures8 : Captures (fun N => 8 * bits N) := by
  apply captures
  apply threshold_atTop _ rate_lt_eight
  apply tendsto_const_nhds.congr
  intro N
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (bits_pos N).ne')]

theorem integer_723_iff :
    (∀ d N : ℕ, ∃ X ≥ N, d * scan (hundredths 723 X) (width X) X < X) ↔ Conjecture :=
  integer_iff captures723

theorem integer_8_iff :
    (∀ d N : ℕ, ∃ X ≥ N, d * scan (8 * bits X) (width X) X < X) ↔ Conjecture :=
  integer_iff captures8

theorem critical_723_iff {A : ℝ} (ha : 0 < A) :
    Sparse (hundredths 723) (criticalWidth A) ↔ Conjecture :=
  critical_iff ha captures723

theorem short_723 :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (h = 1 ↔ Conjecture) ∧ HasDensity Reaches h ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
        Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
        Tendsto (fun X => (scan (hundredths 723 X) (D X) X : ℝ)/X)
          atTop (𝓝 (1-h)) := by
  simp only [scan_eq]
  exact short_windows captures723

end Collatz.Clock
