import Collatz.BiasTargets

/-!
# Parity separates the two outcomes on an arbitrary supercritical horizon
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

noncomputable def excess (t n : ℕ) : ℝ := 2 * (oddInputs t n:ℝ) - t

/-- The centered parity sum of the prefix ending at a prescribed target. -/
theorem good_target {w : ℕ → ℝ} {z N n : ℕ}
    (h : ReachesShortcut z n) (h' : ¬Bad w z N n) :
    (shortcutVisit z n:ℝ) ≤ rate 1 0 * bits N + w N ∧
    |excess (shortcutVisit z n) n| ≤ 3 * w N := by
  have hc := not_or.mp (show ¬(_ ∨ _) from fun hu => h' ⟨h,hu⟩)
  have ha := abs_le.mp (le_of_not_gt hc.1)
  have hb := abs_le.mp (le_of_not_gt hc.2)
  unfold oddVisit at hb
  unfold excess
  rw [double_rate] at ha ⊢
  constructor
  · linarith only [ha.2]
  · rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem excess_split {z n t : ℕ} (h : ReachesShortcut z n)
    (ht : shortcutVisit z n ≤ t) :
    excess t n = excess (shortcutVisit z n) n + excess (t-shortcutVisit z n) z := by
  unfold excess
  rw [split_at_hit h t ht, Nat.cast_add, Nat.cast_sub ht, oddVisit]
  ring

theorem excess_one (t : ℕ) : excess t 1 ∈ Set.Icc (0:ℝ) 1 := by
  have h := ones t
  have hl : (t:ℝ) ≤ 2 * (oddInputs t 1:ℝ) := by exact_mod_cast h.1
  have hu : 2 * (oddInputs t 1:ℝ) ≤ t + 1 := by exact_mod_cast h.2.1
  unfold excess
  constructor <;> linarith only [hl,hu]

theorem excess_fail (t z : ℕ) (hz : 0 < z) (hf : Fails z) :
    (t:ℝ) - 5 * bits z < 4 * excess t z := by
  have h : 5 * (t:ℝ) < 8 * (oddInputs t z:ℝ) + 5 * bits z := by
    exact_mod_cast many_of_fails t z hz hf
  unfold excess
  linarith only [h]

/-- The convergent side lies in a band around zero. -/
theorem rare_hit {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => Reaches n ∧ ∃ t : ℕ,
      rate 1 0 * bits N + w N ≤ t ∧ 4 * w N < |excess t n|) := by
  apply (bad_rare hw (show 0 < 1 from Nat.zero_lt_one)).sub
  filter_upwards [(slack_atTop hw).eventually (eventually_ge_atTop 1)] with N hw' n _ _ hn
  obtain ⟨hn,t,hN,hu⟩ := hn
  by_contra hb
  have h : ReachesShortcut 1 n := (reaches_iff_shortcut _).mp hn
  obtain ⟨h₁,h₂⟩ := good_target h hb
  have hh := abs_le.mp h₂
  have hl := excess_one (t - shortcutVisit 1 n)
  apply hu.not_ge
  rw [excess_split h (Nat.cast_le.mp (h₁.trans hN)), abs_le]
  constructor <;> linarith only [hh.1,hh.2,hl.1,hl.2,hw']

/-- The failing side has positive bias proportional to the time past
the center, up to an error negligible at every super-Gaussian scale. -/
theorem rare_fail {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => Fails n ∧ ∃ t : ℕ, rate 1 0 * bits N + w N ≤ t ∧
      4 * excess t n ≤ (t:ℝ) - rate 1 0 * bits N - 18 * w N) := by
  apply Rare.of_targets
  intro z hz
  apply (bad_rare hw hz).sub
  filter_upwards [(slack_atTop hw).eventually (eventually_ge_atTop (bits z:ℝ))]
    with N hw' n _ _ hn
  by_contra hb
  obtain ⟨h,hf,t,hN,hu⟩ := hn
  obtain ⟨h₁,h₂⟩ := good_target h hb
  have ht' : shortcutVisit z n ≤ t := Nat.cast_le.mp (h₁.trans hN)
  have hf' : Fails z := by
    rw [← shortcutVisit_spec h, fails_shortcut_iterate]
    exact hf
  have he := excess_fail (t - shortcutVisit z n) z hz hf'
  rw [Nat.cast_sub ht'] at he
  rw [excess_split h ht'] at hu
  linarith only [h₁,(abs_le.mp h₂).1,he,hu,hw']

/-- Outside one exceptional set of density zero, every later horizon
and every threshold in the indicated band give the correct decision. -/
theorem uniform_separation {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => ∃ (t : ℕ) (q : ℝ), 4 * w N ≤ q ∧
      4 * q + 18 * w N ≤ (t:ℝ) - rate 1 0 * bits N ∧
      ¬ (q < excess t n ↔ Fails n)) := by
  apply ((rare_hit hw).union (rare_fail hw)).sub
  filter_upwards [(slack_atTop hw).eventually (eventually_ge_atTop 0)] with N hw' n _ _ hn
  obtain ⟨t,q,hl,hu,hd⟩ := hn
  have ht : rate 1 0 * bits N + w N ≤ t := by linarith only [hw',hl,hu]
  by_cases hf : Fails n
  · have hb : ¬ q < excess t n := fun ha => hd (iff_of_true ha hf)
    exact Or.inr ⟨hf,t,ht,by linarith only [hu,hb]⟩
  · have hb : q < excess t n := by
      by_contra ha
      exact hd (iff_of_false ha hf)
    exact Or.inl ⟨not_not.mp hf,t,ht,lt_of_lt_of_le (hl.trans_lt hb) (le_abs_self _)⟩

theorem separation {w q : ℕ → ℝ} {H : ℕ → ℕ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop)
    (hu : ∀ᶠ N in atTop, 4 * w N ≤ q N ∧
      4 * q N + 18 * w N ≤ (H N:ℝ) - rate 1 0 * bits N) :
    Rare (fun N n => ¬ (q N < excess (H N) n ↔ Fails n)) := by
  apply (uniform_separation hw).sub
  filter_upwards [hu] with N hN n _ _ hn
  exact ⟨H N,q N,hN.1,hN.2,hn⟩

/-- A single explicit threshold at every supercritical horizon. -/
theorem late {H : ℕ → ℕ} (hh : Tendsto (cutoff 1 0 H) atTop atTop) :
    Rare (fun N n => ¬ (((H N:ℝ) - rate 1 0 * bits N)/8 < excess (H N) n ↔ Fails n)) := by
  let s := fun N => (H N:ℝ) - rate 1 0 * bits N
  have hw : Tendsto (fun N => s N / 64 / Real.sqrt (bits N)) atTop atTop := by
    apply ((tendsto_const_nhds (x := (1:ℝ)/64)).pos_mul_atTop (by norm_num) hh).congr
    intro N
    unfold cutoff s
    ring
  apply separation (w := fun N => s N / 64) hw
  filter_upwards [(slack_atTop (w := fun N => s N / 64) hw).eventually
    (eventually_ge_atTop 0)] with N hN
  dsimp only [s] at hN ⊢
  constructor <;> linarith only [hN]

end Collatz.Bias
