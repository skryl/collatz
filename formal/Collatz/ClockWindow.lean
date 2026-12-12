import Collatz.ClockApplication
import Collatz.ClockDiscord
import Collatz.ClockTail
import Collatz.ClockRounding

/-!
# Window laws at subcritical widths
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Mean

/-- A missed window for the event E at a common integer deadline. -/
noncomputable def missed (E : ℕ → ℕ → Prop) (k D X : ℕ) : ℝ :=
  (count (Avoids (E k) D) X : ℝ)/X

theorem missed_nonneg (E : ℕ → ℕ → Prop) (k D X : ℕ) : 0 ≤ missed E k D X := by
  unfold missed
  positivity

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ} {E : ℕ → ℕ → Prop}

theorem Tracks.miss (ht : Tracks R a b P s E) (k n : ℕ) :
    missTest P s (-(k:ℝ)) n = if E k n then 0 else 1 := by
  unfold missTest
  simp only [neg_neg, ht.event]

theorem Tracks.agrees (ht : Tracks R a b P s E) (k : ℕ) : Agrees R (E k) := by
  intro t D n hn hm i hi
  have hh := ht.toAdditive.miss_test.equal (-(k:ℝ)) hn hm hi
  rw [ht.miss, ht.miss] at hh
  by_cases he : E k n <;> by_cases he' : E k (n+i) <;> simp_all

theorem full_fraction {l : ℝ} {k : ℕ → ℕ} (hl : Tendsto (fraction E k) atTop (𝓝 l)) :
    Tendsto (fun X => (count (fun n => ¬ E (k X) n) X : ℝ) / X) atTop (𝓝 (1-l)) := by
  apply (tendsto_const_nhds.sub hl).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  unfold fraction
  rw [sub_eq_iff_eq_add', ← add_div, ← Nat.cast_add, count_complement, div_self hp.ne']

/-- Every deadline event with a one-start limit gives the corresponding
window limit, uniformly for log width little-o of the square root of rank. -/
theorem Tracks.short (ht : Tracks R a b P s E)
    {D : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (hs : Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0))
    {l : ℝ} {k : ℕ → ℕ} (hl : Tendsto (fraction E k) atTop (𝓝 l)) :
    Tendsto (fun X => missed E (k X) (D X) X) atTop (𝓝 (1-l)) := by
  have hz := short_discord D hd hs (fun X => E (k X)) (fun _ => ht.agrees _)
  have hu := hz.add (full_fraction hl)
  rw [zero_add] at hu
  apply hu.congr
  intro X
  exact sub_add_cancel _ _

theorem Tracks.short_transition (ht : Tracks R a b P s E)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity P h)
    {D : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (hs : Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0))
    {k : ℕ → ℕ} {t : ℝ} (hk : Tendsto (cutoff a b k) atTop (𝓝 t)) :
    Tendsto (fun X => missed E (k X) (D X) X) atTop (𝓝 (1-h*gaussian a b t)) :=
  ht.short hd hs ((ht.law hh hp).transition k hk)

/-- A window of any positive width cannot miss more often than its anchor. -/
theorem all_widths {k D : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (hl : Tendsto (fraction E k) atTop (𝓝 1)) :
    Tendsto (fun X => missed E (k X) (D X) X) atTop (𝓝 0) := by
  have hu := full_fraction hl
  rw [sub_self] at hu
  refine squeeze_zero (fun X => missed_nonneg _ _ _ _) ?_ hu
  intro X
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  apply Nat.cast_le.mpr
  exact count_mono fun n _ _ he => by simpa using he 0 (hd X)

theorem Tracks.short_center (ht : Tracks R a b P s E) (hr : 0 < rate a b)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity P h)
    {D : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (hs : Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0)) :
    Tendsto (fun X => missed E (rounded a b 0 X) (D X) X) atTop (𝓝 (1-h/2)) := by
  have hl := ht.short_transition hh hp hd hs (rounded_cutoff hr 0)
  rwa [gaussian_half ht.nontrivial, mul_one_div] at hl

end Collatz.Clock
