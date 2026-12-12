import Collatz.ClockWindow
import Collatz.ClockUniform

/-!
# An estimate valid for all deadlines and widths
-/

namespace Collatz.Clock

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ} {E : ℕ → ℕ → Prop}

theorem Tracks.uniform (ht : Tracks R a b P s E)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : Mean.HasDensity P h) (hr : 0 < rate a b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, |(count (E k) N : ℝ)/N -
      h * gaussian a b (displacement a b N k)| < ε := by
  have hc : Curve (fun x => h * gaussian a b x) h := by
    simpa only [mul_one] using (gaussian_curve ht.nontrivial).scale hh.1
  refine hc.uniform (A := fun N k => (count (E k) N : ℝ) / N)
    (M := fun N => (count P N : ℝ) / N) ?_ (fun _ _ => by positivity) ?_ hp
    (fun x => (ht.law hh hp).transition _ (rounded_cutoff hr x)) he
  · intro N i j hij
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono ?_)) (by positivity)
    intro n _ _ hi
    obtain ⟨hn,hs⟩ := (ht.event i n).mp hi
    exact (ht.event j n).mpr ⟨hn, hs.trans (Nat.cast_le.mpr hij)⟩
  · intro N k
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (count_mono fun n _ _ h => ((ht.event k n).mp h).1)) (by positivity)

/-- Gaussian approximation simultaneous in every window width and deadline.
The width cost vanishes uniformly on subcritical ranges. -/
theorem Tracks.all_widths (ht : Tracks R a b P s E)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : Mean.HasDensity P h) (hr : 0 < rate a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k, ∀ D ≥ 1,
      |missed E k D N - (1 - h * gaussian a b (displacement a b N k))| <
        ε + K * (1 + (D.log2 : ℝ)) / Real.sqrt N.log2 := by
  obtain ⟨K,hK,hb⟩ := discord R
  refine ⟨K,hK,fun ε he => ?_⟩
  filter_upwards [ht.uniform hh hp hr he, eventually_ge_atTop (4:ℕ)] with N hn hN
  intro k D hd
  have hpos : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 0 < Real.sqrt N.log2 :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Nat.le_log2 (by omega)).mpr (by omega)))
  let p := (count (fun n => ¬ E k n) N : ℝ) / N
  have hb' : |missed E k D N - p| ≤ K * (1 + (D.log2 : ℝ)) / Real.sqrt N.log2 :=
    (le_div_iff₀' hs).mpr (hb N hN D hd _ (ht.agrees k))
  have hsum : (count (E k) N : ℝ) / N + p = 1 := by
    unfold p
    rw [← add_div, ← Nat.cast_add, Mean.count_complement, div_self hpos.ne']
  rw [add_comm ε]
  refine (abs_sub_le _ p _).trans_lt (add_lt_add_of_le_of_lt hb' ?_)
  rw [show p - (1 - h * gaussian a b (displacement a b N k)) =
    -((count (E k) N : ℝ) / N - h * gaussian a b (displacement a b N k)) by
      linarith only [hsum], abs_neg]
  exact hn k

end Collatz.Clock
