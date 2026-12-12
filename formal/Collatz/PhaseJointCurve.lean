import Collatz.PhaseCentral
import Collatz.PhaseOrdinaryEnergy
import Collatz.PhaseCurveMin

/-!
# Following two cycle phases at arbitrary observation times

The two observations are increasing events when each target follows its
own clock. On each finite sample both events stabilize by some sufficiently
late deadlines.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function

private theorem follows {f : ℕ → ℕ} {k l t i n : ℕ} (h : k ≤ l)
    (hn : f^[k] n = f^[k+i] t) : f^[l] n = f^[l+i] t := by
  rw [← Nat.sub_add_cancel h, add_assoc, iterate_add_apply, iterate_add_apply, hn]

private theorem terminal_times (f : ℕ → ℕ) (t : ℕ) (i D : ℕ → ℕ) :
    ∃ L : ℕ → ℕ, (∀ N, D N ≤ L N) ∧
      ∀ N n, 1 ≤ n → n ≤ N → ∀ k, f^[k] n = f^[k+i N] t →
        f^[L N] n = f^[L N+i N] t := by
  have hx (N : ℕ) : ∃ l ≥ D N, ∀ n ∈ Icc 1 N, ∀ k, f^[k] n = f^[k+i N] t →
      f^[l] n = f^[l+i N] t := by
    have hl : ∀ᶠ l in atTop, ∀ n ∈ Icc 1 N, ∀ k, f^[k] n = f^[k+i N] t →
        f^[l] n = f^[l+i N] t := by
      refine (eventually_all_finset _).mpr fun n _ => ?_
      by_cases h : ∃ k, f^[k] n = f^[k+i N] t
      · obtain ⟨k,hk⟩ := h
        filter_upwards [eventually_ge_atTop k] with l h _ _
        exact follows h hk
      exact Eventually.of_forall fun _ k he => (h ⟨k,he⟩).elim
    exact ((eventually_ge_atTop (D N)).and hl).exists
  choose L hD hL using hx
  exact ⟨L,hD,fun N n hn hu => hL N n (mem_Icc.mpr ⟨hn,hu⟩)⟩

theorem together_uniform {t d e : ℕ} (ht : 0 < t) (hn : t%6 ≠ 4)
    (hd : Cycle shortcut t d) (he : Cycle collatz t e)
    {h : ℝ} (hp : HasDensity (ReachesTarget t) h) (i j : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
      |(count (fun n => shortcut^[k] n = shortcut^[k+i N] t ∧
        collatz^[l] n = collatz^[l+j N] t) N : ℝ)/N -
        h/(d*e) * min (admitted N k) (ordinaryAdmitted N l)| < ε := by
  let A := fun N k l => (count (fun n => shortcut^[k] n = shortcut^[k+i N] t ∧
    collatz^[l] n = collatz^[l+j N] t) N : ℝ)/N
  obtain ⟨K,hK,hK'⟩ := terminal_times shortcut t i (fun N => 5*bits N)
  obtain ⟨L,hL,hL'⟩ := terminal_times collatz t j (fun N => 8*bits N)
  have hk : Tendsto (cutoff 1 0 K) atTop atTop := by
    refine tendsto_atTop_mono ?_ linear_late
    exact fun N => div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (hK N)) le_rfl)
      (Real.sqrt_nonneg _)
  have hl : Tendsto (cutoff 1 1 L) atTop atTop := by
    refine tendsto_atTop_mono ?_ ordinary_linear_late
    exact fun N => div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (hL N)) le_rfl)
      (Real.sqrt_nonneg _)
  have hp' : HasDensity (ReachesShortcut t) h := by
    simpa only [fun n => reachesTarget_iff_shortcut t n hn] using
      (show HasDensity (fun n => ReachesTarget t n) h from hp)
  have hh : h ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨_,hh,hp₀⟩ := target_density t
    rwa [tendsto_nhds_unique hp hp₀]
  have hs := shortcut_law ht hh hp'
  have ho := ordinary_law ht hh hp
  have hr : 0 < rate 1 0 := div_pos (by norm_num) drift_pos
  have hv : 0 < rate 1 1 := div_pos (by norm_num) drift_pos
  have hA {k l : ℕ → ℕ} {a b : ℝ}
      (ha : Tendsto (fraction (ShortcutBy t) k) atTop (𝓝 a))
      (hb : Tendsto (fraction (fun i => Deadline.By i t) l) atTop (𝓝 b)) :
      Tendsto (fun N => A N (k N) (l N)) atTop (𝓝 (min a b / (d*e))) :=
    timed_joint hn hd he ha hb (fun N => k N + i N) (fun N => l N + j N)
  have hup (N k l : ℕ) : A N k l ≤ A N (K N) l :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono fun n hn hu hx =>
      ⟨hK' N n hn hu k hx.1,hx.2⟩)) (Nat.cast_nonneg N)
  have hvp (N k l : ℕ) : A N k l ≤ A N k (L N) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono fun n hn hu hx =>
      ⟨hx.1,hL' N n hn hu l hx.2⟩)) (Nat.cast_nonneg N)
  refine curve_min (A := A) (M := fun N => A N (K N) (L N))
    (div_nonneg hh.1 (by positivity)) ?_ (fun _ _ _ => by unfold A; positivity)
    (fun N k l => (hup N k l).trans (hvp N _ l)) ?_ ?_ ?_ ?_ hε
  · intro N k l k' l' hk hl
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (count_mono fun _ _ _ hx => ⟨follows hk hx.1,follows hl hx.2⟩)) (Nat.cast_nonneg N)
  · simpa only [min_self] using hA (hs.late K hk) (ho.late L hl)
  · intro x y
    rw [div_mul_eq_mul_div,mul_min_of_nonneg _ _ hh.1]
    exact hA (hs.transition _ (rounded_cutoff hr x)) (ho.transition _ (rounded_cutoff hv y))
  · intro x
    refine ⟨fun N => A N (rounded 1 0 x N) (L N),?_,fun N l => hvp N _ l⟩
    have h₁ : h * gaussian 1 0 x ≤ h := mul_le_of_le_one_right hh.1
      ((gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne').mem _).2
    rw [div_mul_eq_mul_div]
    simpa only [min_eq_left h₁] using hA (hs.transition _ (rounded_cutoff hr x)) (ho.late L hl)
  · intro y
    refine ⟨fun N => A N (K N) (rounded 1 1 y N),?_,fun N k => hup N k _⟩
    have h₁ : h * gaussian 1 1 y ≤ h := mul_le_of_le_one_right hh.1
      ((gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne').mem _).2
    rw [div_mul_eq_mul_div]
    simpa only [min_eq_right h₁] using hA (hs.late K hk) (ho.transition _ (rounded_cutoff hv y))

end Collatz.Phase
