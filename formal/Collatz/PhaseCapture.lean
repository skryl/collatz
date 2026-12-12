import Collatz.ClockApplication

/-!
# Capturing a bounded set at a prescribed observation time

Every trajectory in that set at observation time has already made
its first entrance. The first entrance is itself an additive clock,
with total visiting mass at most one.
-/

namespace Collatz.Phase

open Filter Topology Clock
open scoped Classical

private def under (B n : ℕ) : Prop :=
  0 < n ∧ ∃ i : ℕ, shortcut^[i] n < B

private theorem under_step {B n : ℕ} (hn : 2^B < n) :
    under B n ↔ under B (shortcut n) := by
  have hv : B < n := Nat.lt_two_pow_self.trans hn
  have hp : 0 < n := by omega
  constructor
  · rintro ⟨_, _ | i,hi⟩
    · exact (hv.not_ge (le_of_lt hi)).elim
    exact ⟨shortcut_pos hp, i, hi⟩
  · rintro ⟨_,i,hi⟩
    exact ⟨hp,i+1,hi⟩

private noncomputable def firstUnder (B n : ℕ) : ℕ :=
  if h : under B n then Nat.find h.2 else 0

private theorem firstUnder_step {B n : ℕ} (hn : 2^B < n) (h : under B n) :
    firstUnder B n = firstUnder B (shortcut n) + 1 := by
  have h' := (under_step hn).mp h
  rw [firstUnder, firstUnder, dite_eq_left h, dite_eq_left h']
  apply le_antisymm
  · exact Nat.find_min' h.2 (Nat.find_spec h'.2)
  · have hs := Nat.find_spec h.2
    cases he : Nat.find h.2 with
    | zero =>
      rw [he, Function.iterate_zero_apply] at hs
      exact ((Nat.lt_two_pow_self.trans hn).not_ge hs.le).elim
    | succ i =>
      rw [he, Function.iterate_succ_apply] at hs
      exact Nat.succ_le_succ (Nat.find_min' h'.2 hs)

private def captured (B k n : ℕ) : Prop := under B n ∧ firstUnder B n ≤ k

private theorem capture_tracks (B : ℕ) :
    Tracks B 1 0 (under B) (fun n => firstUnder B n) (captured B) := by
  have hs : Additive B 1 0 (under B) (fun n => firstUnder B n) := by
    refine ⟨fun _ hn => under_step hn, ?_⟩
    intro n hn hh
    simp [firstUnder_step hn hh]
  refine ⟨hs,fun h => (Nat.lt_irrefl 0 h.1),
    (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',?_⟩
  intro k n
  rw [captured, Nat.cast_le]

theorem capture_upper (B : ℕ) {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s)) {a : ℝ} (ha : gaussian 1 0 s < a) :
    ∀ᶠ N in atTop, (count (fun n => shortcut^[k N] n < B) N : ℝ)/N ≤ a := by
  obtain ⟨h, hh, hd⟩ := Mean.density (under B) (2^B+1)
    (fun n hn => (under_step (show 2^B < n from hn)).symm)
  have hl := ((capture_tracks B).law hh hd).transition k hk
  have hg : 0 ≤ gaussian 1 0 s := by unfold gaussian; positivity
  have ht : h * gaussian 1 0 s < a := (mul_le_of_le_one_left hg hh.2).trans_lt ha
  filter_upwards [hl.eventually_lt_const ht] with N hN
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (count_mono ?_)) (Nat.cast_nonneg N)) hN.le
  intro n hn _ hm
  have hu : under B n := ⟨hn,k N,hm⟩
  refine ⟨hu,?_⟩
  rw [firstUnder, dite_eq_left hu]
  exact Nat.find_min' hu.2 hm

end Collatz.Phase
