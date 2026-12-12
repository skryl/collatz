import Collatz.PhaseTimed

/-!
# Intersecting two deterministic deadlines

If the two clocks cannot appear in opposite order by more than a
bounded number of steps on each multiplicative interval, their
capture events are asymptotically nested. One can restrict both
events to the same arbitrary moving subset.
-/

namespace Collatz.Phase

open Finset Filter Topology

private theorem small_inputs (D N : ℕ) (hd : 0 < D) :
    count (fun n => D*n < N) N ≤ N/D := by
  have hs : anchors (fun n => D*n < N) N ⊆ Icc 1 (N/D) := by
    intro n hn
    obtain ⟨hl,_,hh⟩ := mem_anchors.mp hn
    exact mem_Icc.mpr ⟨hl, (Nat.le_div_iff_mul_le hd).mpr ((mul_comm n D).trans_le hh.le)⟩
  simpa only [count, Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hs

private theorem nested {P : ℕ → Prop} {c w : ℕ → ℕ}
    {D m : ℕ} (hd : 0 < D)
    (ho : ∀ x y : ℕ, 0 < x → 0 < y → P x → P y →
      y ≤ D*x → c x + m ≤ c y → w x ≤ w y)
    (R : ℕ → Prop) (N k L : ℕ) :
    min (count (fun n => (P n ∧ c n ≤ k) ∧ R n) N)
      (count (fun n => (P n ∧ w n ≤ L) ∧ R n) N) ≤
      count (fun n => (P n ∧ c n ≤ k ∧ w n ≤ L) ∧ R n) N +
      (N/D + (count (fun n => P n ∧ c n = 0) N +
        count (fun n => P n ∧ k-m < c n ∧ c n ≤ k-m+m) N)) := by
  by_cases hy : ∃ y, 0 < y ∧ y ≤ N ∧ P y ∧ w y ≤ L ∧ k < c y
  · obtain ⟨y,hy,hy',hp,hw,hk⟩ := hy
    apply le_trans (min_le_left _ _)
    refine le_trans (count_mono ?_) ((count_or_le _ _ _).trans (Nat.add_le_add_left
      ((count_or_le _ _ _).trans (Nat.add_le_add (small_inputs D N hd)
        (count_or_le _ _ _))) _))
    intro x hx _ h
    obtain ⟨⟨hp',hc⟩,hr⟩ := h
    by_cases hsmall : D*x < N
    · exact Or.inr (Or.inl hsmall)
    by_cases hz : c x = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hp',hz⟩))
    by_cases hband : k-m < c x
    · exact Or.inr (Or.inr (Or.inr ⟨hp',hband,by omega⟩))
    exact Or.inl ⟨⟨hp',hc,(ho x y hx hy hp' hp (by omega) (by omega)).trans hw⟩,hr⟩
  · apply le_trans (min_le_right _ _)
    refine le_trans (count_mono ?_) (Nat.le_add_right _ _)
    intro x hx hx' h
    exact ⟨⟨h.1.1,le_of_not_gt (fun hc => hy ⟨x,hx,hx',h.1.1,h.1.2,hc⟩),h.1.2⟩,h.2⟩

theorem min_frequency {P : ℕ → Prop} {c w : ℕ → ℕ} {h : ℝ} (hu : Uniform P c h)
    (ho : ∀ D : ℕ, ∃ m : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → P x → P y →
      y ≤ D*x → c x + m ≤ c y → w x ≤ w y)
    (R : ℕ → ℕ → Prop) {k L : ℕ → ℕ} {a b : ℝ}
    (ha : Tendsto (fun N => (count (fun n => (P n ∧ c n ≤ k N) ∧ R N n) N : ℝ)/N)
      atTop (𝓝 a))
    (hb : Tendsto (fun N => (count (fun n => (P n ∧ w n ≤ L N) ∧ R N n) N : ℝ)/N)
      atTop (𝓝 b)) :
    Tendsto (fun N => (count (fun n => (P n ∧ c n ≤ k N ∧ w n ≤ L N) ∧ R N n) N : ℝ)/N)
      atTop (𝓝 (min a b)) := by
  have hm := ha.min hb
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨D,hD⟩ := exists_nat_gt (1/(min a b-x))
    have hd' : (0:ℝ) < D := lt_trans (one_div_pos.mpr (sub_pos.mpr hx)) hD
    have hd : 0 < D := Nat.cast_pos.mp hd'
    have hsmall : x + 1 / (D:ℝ) < min a b := by
      have := (div_lt_iff₀ hd').mpr ((div_lt_iff₀ (sub_pos.mpr hx)).mp hD
        |>.trans_eq (mul_comm _ _))
      linarith
    obtain ⟨m,ho'⟩ := ho D
    have hh := (hm.sub (atom hu (fun _ => 0))).sub (band_zero hu (fun N => k N-m) m)
    rw [sub_zero, sub_zero] at hh
    filter_upwards [hh.eventually (lt_mem_nhds hsmall), eventually_ge_atTop (1:ℕ)] with N hN hn
    have hv : (0:ℝ) < N := Nat.cast_pos.mpr hn
    have hratio : ((N/D:ℕ):ℝ)/N ≤ 1/(D:ℝ) := by
      rw [div_le_div_iff₀ hv hd', one_mul]
      exact_mod_cast Nat.div_mul_le_self N D
    have hc := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (nested hd ho' (R N) N (k N) (L N))) hv.le
    simp only [Nat.cast_min, Nat.cast_add, add_div, ← min_div_div_right hv.le] at hc
    linarith only [hc,hN,hratio]
  · intro x hx
    filter_upwards [hm.eventually_lt_const hx] with N hN
    refine lt_of_le_of_lt (le_min ?_ ?_) hN
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (count_mono fun _ _ _ p => ⟨⟨p.1.1,p.1.2.1⟩,p.2⟩)) (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (count_mono fun _ _ _ p => ⟨⟨p.1.1,p.1.2.2⟩,p.2⟩)) (Nat.cast_nonneg _)

end Collatz.Phase
