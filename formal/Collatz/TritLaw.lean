import Collatz.BarrierTrip

/-!
# Weighted pair counts at fixed odd-input counts
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


noncomputable def odds : ℝ := 1709000051/1000000000
noncomputable def p : ℝ := 1709000051/2709000051
noncomputable def b : ℝ := 1000000000/2709000051
noncomputable def rate : ℝ := 17171/50000

theorem odds_pos : 0 < odds := by unfold odds; norm_num
theorem p_pos : 0 < p := by unfold p; norm_num
theorem b_pos : 0 < b := by unfold b; norm_num
theorem rate_pos : 0 < rate := by unfold rate; norm_num

noncomputable def wt (u f : ℕ) : ℝ := odds^f/(1+odds)^u

theorem wt_pos (u f : ℕ) : 0 < wt u f := by
  have := odds_pos
  unfold wt
  positivity

theorem wt_even (u f : ℕ) : wt (u+1) f = b * wt u f := by
  unfold wt
  rw [pow_succ, div_mul_eq_div_div, div_eq_mul_one_div, mul_comm,
    show (1:ℝ)/(1+odds) = b by unfold b odds; norm_num]

theorem wt_odd (u f : ℕ) : wt (u+1) (f+1) = p * wt u f := by
  unfold wt
  rw [pow_succ, pow_succ, mul_div_mul_comm,
    show odds/(1+odds) = p by unfold p odds; norm_num, mul_comm]

theorem endwt (u f : ℕ) : ((ending u f).card:ℝ)*wt u f ≤ 1 := by
  have h : ∀ z ∈ ending u f, 0 ≤ z ∧ z < 0 + 2 ^ u := by
    intro z hz
    rw [zero_add]
    exact ⟨Nat.zero_le _, mem_range.mp (mem_filter.mp hz).1⟩
  have ha := odds_pos
  rw [wt, ← mul_div_assoc]
  refine (div_le_one (by positivity)).mpr ?_
  apply le_trans _ (Trace.interval_parity_sum u 0 (ending u f) h odds ha.le)
  rw [← nsmul_eq_mul, ← sum_const]
  exact le_of_eq (sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2])

def mainPairs (m u v c x : ℕ) : Finset (ℕ × ℕ) :=
  ((ending u m) ×ˢ (ending v m)).filter fun z =>
    shortcut^[u] z.1 ≡ c * shortcut^[v] z.2 + x [MOD 3^m]

def auxPairs (m u v c x : ℕ) : Finset (ℕ × ℕ) :=
  ((ending u (m-1)) ×ˢ (ending v m)).filter fun z =>
    3 * shortcut^[u] z.1 + 1 ≡ c * shortcut^[v] z.2 + x [MOD 3^m]

noncomputable def mainMass (m u v c x : ℕ) : ℝ :=
  ((mainPairs m u v c x).card:ℝ)*wt u m*wt v m

noncomputable def auxMass (m u v c x : ℕ) : ℝ :=
  ((auxPairs m u v c x).card:ℝ)*wt u (m-1)*wt v m

theorem mainMass_nonneg (m u v c x : ℕ) : 0 ≤ mainMass m u v c x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wt_pos ..).le) (wt_pos ..).le

theorem auxMass_nonneg (m u v c x : ℕ) : 0 ≤ auxMass m u v c x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (wt_pos ..).le) (wt_pos ..).le

private theorem mass_le {u f v g : ℕ} {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ (ending u f) ×ˢ (ending v g)) :
    (S.card:ℝ)*wt u f*wt v g ≤ 1 := by
  have h := card_le_card hs
  rw [card_product] at h
  calc
    _ ≤ (((ending u f).card*(ending v g).card:ℕ):ℝ)*wt u f*wt v g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr h) (wt_pos ..).le) (wt_pos ..).le
    _ = ((ending u f).card*wt u f)*((ending v g).card*wt v g) := by push_cast; ring
    _ ≤ 1 * 1 := mul_le_mul (endwt ..) (endwt ..)
      (mul_nonneg (Nat.cast_nonneg _) (wt_pos ..).le) zero_le_one
    _ = 1 := one_mul _

theorem mainMass_le (m u v c x : ℕ) : mainMass m u v c x ≤ 1 :=
  mass_le (filter_subset _ _)

theorem auxMass_le (m u v c x : ℕ) : auxMass m u v c x ≤ 1 :=
  mass_le (filter_subset _ _)

theorem mainMass_congr {m x y : ℕ} (u v c : ℕ) (h : x ≡ y [MOD 3^m]) :
    mainMass m u v c x = mainMass m u v c y := by
  have he : mainPairs m u v c x = mainPairs m u v c y := by
    refine filter_congr (fun z _ => ?_)
    exact ⟨fun ht => ht.trans (h.add_left _), fun ht => ht.trans (h.symm.add_left _)⟩
  rw [mainMass, mainMass, he]

theorem auxMass_congr {m x y : ℕ} (u v c : ℕ) (h : x ≡ y [MOD 3^m]) :
    auxMass m u v c x = auxMass m u v c y := by
  have he : auxPairs m u v c x = auxPairs m u v c y := by
    refine filter_congr (fun z _ => ?_)
    exact ⟨fun ht => ht.trans (h.add_left _), fun ht => ht.trans (h.symm.add_left _)⟩
  rw [auxMass, auxMass, he]

end Collatz.Trit
