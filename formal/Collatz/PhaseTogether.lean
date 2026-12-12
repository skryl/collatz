import Collatz.PhaseParity

/-!
# Joint observation of the ordinary and shortcut cycles

The ordinary first visit is the sum of two additive clocks at
targets that cannot be skipped. A finite change of variables on
residues shows that it is jointly uniform with the shortcut time.
The two observation times can be chosen independently.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

private theorem quotient_mod {d : ℕ} (hd : 0 < d) (e x j i : ℕ) :
    x ≡ j%d+d*i [MOD d*e] ↔ x ≡ j [MOD d] ∧ x/d ≡ i [MOD e] := by
  have hs (hx : x ≡ j [MOD d]) : x ≡ j%d+d*i [MOD d*e] ↔ x/d ≡ i [MOD e] := by
    change x%d = j%d at hx
    conv => lhs; lhs; rw [← Nat.mod_add_div x d, hx]
    rw [Nat.ModEq.add_iff_left (Nat.ModEq.refl _), Nat.ModEq.mul_left_cancel_iff' hd.ne']
  constructor
  · intro h
    have hx : x ≡ j [MOD d] := by
      simpa [Nat.ModEq] using h.of_mul_right e
    exact ⟨hx, (hs hx).mp h⟩
  · exact fun h => (hs h.1).mpr h.2

private theorem sum_mod {d e : ℕ} (he : 0 < e) {x y : ℕ}
    (hx : x ≡ y [MOD d*e]) (w k : ℕ) :
    w ≡ k+e-y%e [MOD e] ↔ x+w ≡ k [MOD e] := by
  have hy : y%e ≤ k+e := by have := Nat.mod_lt y he; omega
  have hz : x ≡ y%e [MOD e] := by simpa [Nat.ModEq] using hx.of_mul_left d
  rw [← Nat.ModEq.add_iff_left hz, Nat.add_sub_of_le hy]
  simp [Nat.ModEq]

theorem shear_sum (P : ℕ → Prop) (c w : ℕ → ℕ) {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (N j k : ℕ) :
    (∑ i ∈ range e, (count (fun n =>
      P n ∧ c n ≡ j%d+d*i [MOD d*e] ∧ w n ≡ k+e-(j%d+d*i)%e [MOD e]) N : ℝ)) =
    (count (fun n => P n ∧ c n ≡ j [MOD d] ∧ c n + w n ≡ k [MOD e]) N : ℝ) := by
  simp only [count_as_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_eq_single_of_mem (c n/d%e) (mem_range.mpr (Nat.mod_lt _ he))]
  · have heq (i : ℕ) : ((c n ≡ j%d+d*i [MOD d*e]) ∧ w n ≡ k+e-(j%d+d*i)%e [MOD e]) ↔
        (c n ≡ j [MOD d] ∧ c n/d ≡ i [MOD e]) ∧ c n + w n ≡ k [MOD e] := by
      rw [← quotient_mod hd, and_congr_right_iff]
      exact fun h => sum_mod he h _ _
    simp [flag, heq, show c n/d ≡ c n/d%e [MOD e] by simp [Nat.ModEq]]
  · intro i hi hi'
    have hz : ¬ c n ≡ j%d+d*i [MOD d*e] := by
      intro hz
      have := ((quotient_mod hd _ _ _ _).mp hz).2
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)] at this
      exact hi' this.symm
    simp [flag, hz]

theorem Joint.add_right {P : ℕ → Prop} {c w : ℕ → ℕ} {h : ℝ} (hj : Joint P c w h) :
    Joint P c (fun n => c n + w n) h := by
  intro d e hd he j k
  have ht := tendsto_finsetSum (range e) (fun i _ =>
    hj (Nat.mul_pos hd he) he (fun N => j N%d+d*i) (fun N => k N+e-(j N%d+d*i)%e))
  simp only [← Finset.sum_div, shear_sum P c w hd he, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_mul] at ht
  have hq : (e : ℝ) * h / (d*e*e) = h/(d*e) := by
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    have he' : 0 < (e : ℝ) := by exact_mod_cast he
    field_simp
  rwa [hq] at ht

theorem visits_joint {t : ℕ} (ht : t%6 ≠ 4) {h : ℝ} (hp : HasDensity (ReachesTarget t) h) :
    Joint (ReachesTarget t) (shortcutVisit t) (visit t) h := by
  have he : ReachesTarget t = ReachesShortcut t :=
    funext (fun n => propext (reachesTarget_iff_shortcut t n ht))
  rw [he] at hp ⊢
  intro d e hd ha j k
  simp only [fun n => visit_eq_shortcut_add_odd t n ht]
  exact Joint.add_right (shortcut_joint hp) hd ha j k

private theorem two_hits {P : ℕ → Prop} {B C : ℕ → ℕ → Prop} {a : ℝ}
    (hp : HasDensity P a)
    (hb : Tendsto (fun N => (count (B N) N : ℝ)/N) atTop (𝓝 a))
    (hc : Tendsto (fun N => (count (C N) N : ℝ)/N) atTop (𝓝 a))
    (hb' : ∀ N n, B N n → P n) (hc' : ∀ N n, C N n → P n) :
    Tendsto (fun N => (count (fun n => B N n ∧ C N n) N : ℝ)/N) atTop (𝓝 a) := by
  have hlo := (hb.add hc).sub hp
  rw [add_sub_cancel_right] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hb ?_ ?_
  · intro N
    dsimp only
    rw [sub_le_iff_le_add, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr
      (card_overlap (C := fun n => B N n ∧ C N n) N (hc' N) (hb' N) (fun _ b c => ⟨c,b⟩))
  · intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (count_mono fun _ _ _ h => h.1)

/-- Independent phases on the common visiting mass, with arbitrary
deterministic observation times beyond the two first-visit thresholds.
Each cycle may be marked at any target the shortcut cannot omit. -/
theorem together {t d e : ℕ} (ht : 0 < t) (hn : t%6 ≠ 4)
    (hd : Cycle shortcut t d) (he : Cycle collatz t e)
    {h : ℝ} (hp : HasDensity (ReachesTarget t) h) {k L : ℕ → ℕ}
    (hk : Tendsto (cutoff 1 0 k) atTop atTop) (hL : Tendsto (cutoff 1 1 L) atTop atTop)
    (i j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[i N] t ∧
        collatz^[L N] n = collatz^[j N] t) N : ℝ)/N) atTop (𝓝 (h/(d*e))) := by
  have hh : ReachesTarget t = ReachesShortcut t :=
    funext (fun n => propext (reachesTarget_iff_shortcut t n hn))
  obtain ⟨_,_,hp₀,hl⟩ := ordinary_targets ht
  obtain rfl := tendsto_nhds_unique hp hp₀
  have hp' : HasDensity (ReachesShortcut t) h := hh ▸ hp
  obtain ⟨_,_,hp₁,hs,_⟩ := shortcut_targets ht
  obtain rfl := tendsto_nhds_unique hp' hp₁
  have hb : Tendsto
      (fun N => (count (fun n => ReachesTarget t n ∧ shortcutVisit t n ≤ k N) N : ℝ)/N)
      atTop (𝓝 h) := by
    simp only [hh, shortcutVisit_le_iff]
    exact hs.late k hk
  have hc : Tendsto
      (fun N => (count (fun n => ReachesTarget t n ∧ visit t n ≤ L N) N : ℝ)/N)
      atTop (𝓝 h) := by
    simp only [visit_le_iff]
    exact hl.late L hL
  have hboth := two_hits hp hb hc (fun _ _ h => h.1) (fun _ _ h => h.1)
  have hu := visits_joint hn hp hd.pos he.pos
    (fun N => k N+d-i N%d) (fun N => L N+e-j N%e)
  refine transfer hp hboth hu (fun _ _ h => h.1.1) ?_ (fun _ _ h => h.1) ?_
  · intro N n h
    exact back_to_target he.pos he.lap h.2
  · intro N n h
    have ha := shortcutVisit_spec ((reachesTarget_iff_shortcut t n hn).mp h.1.1)
    have ho := visit_spec h.2.1
    rw [and_iff_right h.1.1, phase_iff hd.pos hd.lap hd.distinct h.1.2 ha,
      phase_iff he.pos he.lap he.distinct h.2.2 ho]

theorem together_one {h : ℝ} (hp : HasDensity Reaches h) {k L : ℕ → ℕ}
    (hk : Tendsto (cutoff 1 0 k) atTop atTop) (hL : Tendsto (cutoff 1 1 L) atTop atTop)
    (i j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[i N] 1 ∧
        collatz^[L N] n = collatz^[j N] 1) N : ℝ)/N) atTop (𝓝 (h/6)) := by
  convert together (by decide) (by decide) shortcut_one ordinary_one hp hk hL i j using 2
  norm_num

end Collatz.Phase
