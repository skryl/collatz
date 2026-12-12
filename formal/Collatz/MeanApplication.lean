import Collatz.MeanLimit
import Collatz.MeanWindows
import Collatz.Predecessors

/-!
# Natural densities and coverage below the critical scale

This file gives an unconditional law for subcritical windows. No
positive-density theorem is required to establish these limits.
-/

namespace Collatz.Mean

open Collatz.Passage Finset Filter Topology
open scoped Classical

def HasDensity (P : ℕ → Prop) (h : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (count P N : ℝ)/N) atTop (𝓝 h)

/-- Zero at the excluded input, so the only discrepancy is the right endpoint. -/
noncomputable def flag (P : ℕ → Prop) (n : ℕ) : ℝ :=
  if 0 < n ∧ P n then 1 else 0

theorem flag_bound (P : ℕ → Prop) (n : ℕ) : flag P n ∈ Set.Icc (0:ℝ) 1 := by
  unfold flag
  split <;> simp

theorem flag_label {P : ℕ → Prop} {B : ℕ}
    (h : ∀ n ≥ B, P (shortcut n) ↔ P n) : Label (B+1) (flag P) := by
  refine ⟨flag_bound _,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  simp only [flag, shortcut_pos hp, hp, h n (by omega)]

theorem count_eq_avg (P : ℕ → Prop) (N : ℕ) :
    (count P N : ℝ)/N = avg N (flag P) + flag P N / N := by
  have he : ((range (N+1)).filter fun n => 0 < n ∧ P n) = anchors P N := by
    ext n
    simp only [mem_filter, mem_range, mem_anchors, Nat.lt_succ_iff]
    exact and_left_comm
  have hs : (count P N : ℝ) = ∑ n ∈ range (N+1), flag P n := by
    unfold flag count
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  rw [hs, sum_range_succ, add_div]
  rfl

theorem flag_zero (P : ℕ → Prop) :
    Tendsto (fun N : ℕ => flag P N / N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 1 / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun n => div_nonneg (flag_bound P n).1 (Nat.cast_nonneg n))
    (fun n => div_le_div_of_nonneg_right (flag_bound P n).2 (Nat.cast_nonneg n)) h

theorem density_iff (P : ℕ → Prop) (l : ℝ) :
    HasDensity P l ↔ Tendsto (fun N => avg N (flag P)) atTop (𝓝 l) := by
  unfold HasDensity
  simp only [count_eq_avg]
  constructor
  · intro h
    simpa using h.sub (flag_zero P)
  · intro h
    simpa using h.add (flag_zero P)

/-- Every eventually invariant set has a natural density. -/
theorem density (P : ℕ → Prop) (B : ℕ) (h : ∀ n ≥ B, P (shortcut n) ↔ P n) :
    ∃ l : ℝ, l ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity P l := by
  obtain ⟨l, hl⟩ := (flag_label h).hasMean
  exact ⟨l, isClosed_Icc.mem_of_tendsto hl
    (Eventually.of_forall (flag_label h).avg), (density_iff _ _).mpr hl⟩

/-- One cutoff controls the discrepancy for every such set. -/
theorem uniform_density (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P : ℕ → Prop, (∀ n ≥ B, P (shortcut n) ↔ P n) →
      ∀ l : ℝ, HasDensity P l → |(count P N : ℝ)/N - l| ≤ ε := by
  obtain ⟨N₁,h₁⟩ := uniform_mean (B+1) (ε/2) (by positivity)
  obtain ⟨N₂,h₂⟩ := exists_nat_gt (1/(ε/2))
  refine ⟨N₁+N₂+1, ?_⟩
  intro N hn P h l hl
  have ha := h₁ N (by omega) (flag P) (flag_label h) l ((density_iff P l).mp hl)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hb : 1 / (N:ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hN, mul_comm, ← div_le_iff₀ (by positivity : 0 < ε/2)]
    exact h₂.le.trans (Nat.cast_le.mpr (by omega))
  have hc := (div_le_div_of_nonneg_right (flag_bound P N).2 hN.le).trans hb
  have hd := div_nonneg (flag_bound P N).1 hN.le
  rw [count_eq_avg, abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,hc,hd]

private theorem target_step {t n : ℕ} (hn : t < n) :
    ReachesTarget t (collatz n) ↔ ReachesTarget t n := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1, hk⟩
  · rintro ⟨_ | k, hk⟩
    · exact (hn.ne' hk).elim
    · exact ⟨k,hk⟩

/-- Ordinary visits, including visits on the intermediate odd branch. -/
theorem target_density (t : ℕ) :
    ∃ l : ℝ, l ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity (ReachesTarget t) l := by
  apply density _ (t+1)
  intro n hn
  by_cases he : n % 2 = 0
  · rw [show shortcut n = collatz n by simp [shortcut, collatz, he]]
    exact target_step hn
  rw [shortcut_eq_two_steps he]
  have hh : t < collatz n := by simp [collatz, he]; omega
  exact (target_step hh).trans (target_step hn)

/-- Taking complements preserves the natural density. -/
theorem HasDensity.compl {P : ℕ → Prop} {l : ℝ} (h : HasDensity P l) :
    HasDensity (fun n => ¬ P n) (1-l) := by
  unfold HasDensity at *
  apply (tendsto_const_nhds.sub h).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have he : (count P X : ℝ) + count (fun n => ¬P n) X = X := by
    exact_mod_cast count_complement P X
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, he, div_self hp.ne']

/-- The same density controls every subcritical sequence of widths.
The limit does not prescribe the numerical value of the density. -/
theorem subcritical_law :
    ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity Reaches h ∧ HasDensity Fails (1-h) ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
        Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
        Tendsto (fun X => (count (Misses (D X)) X : ℝ)/X) atTop (𝓝 (1-h)) := by
  obtain ⟨l,hp,hl⟩ := density Reaches 0 (fun n _ => reaches_shortcut n)
  have hf : HasDensity Fails (1-l) := hl.compl
  refine ⟨l,hp,hl,hf,?_⟩
  intro D hd hs
  unfold HasDensity at hf
  simpa only [sub_add_cancel, zero_add] using (subcritical_gap D hd hs).add hf

end Collatz.Mean
