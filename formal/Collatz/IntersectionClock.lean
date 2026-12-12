import Collatz.IntersectionFinite
import Collatz.ClockAllWidths

/-!
# Additive clocks for first entry, including fixed shifts in either direction
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

variable {f : ℕ → ℕ} {R n : ℕ}

/-- The extra ordinary step at an odd input is absent on the shortcut clock. -/
noncomputable def cost (f : ℕ → ℕ) : ℝ := if f = shortcut then 0 else 1

@[simp] theorem cost_T : cost shortcut = 0 := by simp [cost]

@[simp] theorem cost_C : cost collatz = 1 := by
  have hn : collatz ≠ shortcut := fun h => by
    have := congrFun h 1
    exact absurd this (by decide)
  simp [cost, hn]

theorem cost_nonneg (f : ℕ → ℕ) : 0 ≤ cost f := by
  unfold cost
  split <;> norm_num

theorem positive_rate (f : ℕ → ℕ) : 0 < rate 1 (cost f) :=
  div_pos (by have := cost_nonneg f; positivity) drift_pos

theorem positive_amplitude (f : ℕ → ℕ) : 0 < amplitude 1 (cost f) :=
  amplitude_pos zero_le_one (cost_nonneg f) (by have := cost_nonneg f; positivity)

noncomputable def profile (f : ℕ → ℕ) (N k : ℕ) : ℝ :=
  gaussian 1 (cost f) (displacement 1 (cost f) N k)

theorem profile_mem (f : ℕ → ℕ) (N k : ℕ) : profile f N k ∈ Set.Icc (0:ℝ) 1 :=
  (gaussian_curve (positive_amplitude f).ne').mem _

theorem lands_step (hn : 2^R < n) : Lands R n ↔ Lands R (shortcut n) := by
  constructor
  · rintro ⟨_ | i,hi⟩
    · exact (hn.not_ge hi).elim
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i+1,hi⟩

theorem least_low (h : Lands R n) : Branch.least n ≤ 2^R := by
  obtain ⟨i,hi⟩ := h
  have he : Branch.least (shortcut^[i] n) = Branch.least n := by
    clear hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', Branch.least_shortcut]
      exact ih
  exact he ▸ ((Branch.least_le _).trans hi)

/-- One shortcut step expressed on the selected clock. All intermediate values
are still strictly above the barrier. -/
private theorem one_step (hf : Allowed f) (hn : 2^R < n) :
    ∃ t : ℕ, (t:ℝ) = 1 + cost f * (n%2 : ℕ) ∧ f^[t] n = shortcut n ∧
      ∀ j < t, 2^R < f^[j] n := by
  rcases hf with rfl|rfl
  · refine ⟨1, by simp, rfl, ?_⟩
    intro j hj
    rw [show j = 0 by omega]
    exact hn
  by_cases he : n%2 = 0
  · refine ⟨1, by simp [he], ?_, ?_⟩
    · simp [shortcut,collatz,he]
    intro j hj
    rw [show j = 0 by omega]
    exact hn
  refine ⟨2, by norm_num [show n%2 = 1 by omega], (shortcut_eq_two_steps he).symm, ?_⟩
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact hn
  change 2^R < collatz n
  rw [collatz, ite_eq_right he]
  omega

noncomputable def time (f : ℕ → ℕ) (R n : ℕ) : ℕ :=
  if h : ∃ i, f^[i] n ≤ 2^R then Nat.find h else 0

theorem low_iff (hf : Allowed f) (R n : ℕ) : (∃ i, f^[i] n ≤ 2^R) ↔ Lands R n := by
  rw [← enter_iff hf]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,i,le_rfl,hi⟩, fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩⟩

theorem time_hit (hf : Allowed f) (h : Lands R n) : f^[time f R n] n ≤ 2^R := by
  have hh := (low_iff hf R n).mpr h
  rw [time, dite_eq_left hh]
  exact Nat.find_spec hh

theorem time_min {j : ℕ} (h : f^[j] n ≤ 2^R) : time f R n ≤ j := by
  have hh : ∃ i, f^[i] n ≤ 2^R := ⟨j,h⟩
  rw [time, dite_eq_left hh]
  exact Nat.find_min' hh h

theorem time_step (hf : Allowed f) (hn : 2^R < n) (h : Lands R n) :
    (time f R n : ℝ) = time f R (shortcut n) + (1 + cost f * (n%2 : ℕ)) := by
  obtain ⟨t,ht,he,hp⟩ := one_step hf hn
  rw [← ht,← Nat.cast_add]
  congr 1
  apply le_antisymm
  · apply time_min
    rw [iterate_add_apply,he]
    exact time_hit hf ((lands_step hn).mp h)
  have hj := time_hit hf h
  have hl : t ≤ time f R n := le_of_not_gt fun hg => (hp _ hg).not_ge hj
  obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le hl
  rw [hj',add_comm t j,iterate_add_apply,he] at hj
  rw [hj',add_comm t j]
  exact Nat.add_le_add_right (time_min hj) _

/-- Positive starts that reach the low set in the indicated component. -/
def Retained (R m n : ℕ) : Prop := 0 < n ∧ Lands R n ∧ Branch.least n = m

/-- Shifting a deadline by two fixed nonnegative integers handles either sign
of the displacement, including deadlines shorter than the reserved time. -/
def Seen (f : ℕ → ℕ) (R u v k n : ℕ) : Prop :=
  0 < n ∧ ∃ i, i + u ≤ k + v ∧ Enter f R i n

def Labelled (f : ℕ → ℕ) (R u v m k n : ℕ) : Prop :=
  Seen f R u v k n ∧ Branch.least n = m

theorem retained_step (m : ℕ) (hn : 2^R < n) :
    Retained R m n ↔ Retained R m (shortcut n) := by
  have hp := lt_of_le_of_lt (Nat.zero_le _) hn
  simp only [Retained, hp, shortcut_pos hp, Branch.least_shortcut, lands_step hn]

theorem retained_density (R m : ℕ) :
    ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity (Retained R m) h :=
  Mean.density _ (2^R+1) fun _ hn => (retained_step m hn).symm

theorem entry_tracks (hf : Allowed f) (R u v m : ℕ) :
    Tracks R 1 (cost f) (Retained R m)
      (fun n => (time f R n:ℝ) + u - v) (Labelled f R u v m) := by
  refine ⟨⟨fun _ => retained_step m,?_⟩,fun h => (Nat.lt_irrefl 0 h.1),
    (positive_amplitude f).ne',?_⟩
  · intro n hn h
    rw [time_step hf hn h.2.1]
    ring
  intro k n
  rw [sub_le_iff_le_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
  constructor
  · rintro ⟨⟨hp,i,hi,j,hj,h⟩,he⟩
    have ht := time_min h
    exact ⟨⟨hp,(low_iff hf _ _).mp ⟨j,h⟩,he⟩,by omega⟩
  · rintro ⟨⟨hp,h,he⟩,ht⟩
    exact ⟨⟨hp,_,ht,_,le_rfl,time_hit hf h⟩,he⟩

end Collatz.Intersection
