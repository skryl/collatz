import Collatz.PhaseLimit
import Collatz.ClockApplication

/-!
# First-visit clock residues

For each positive target the shortcut time and odd count before its
first shortcut hit are jointly uniform in any two fixed moduli, on
the visiting mass. For the ordinary map the corresponding coordinates
are counts of even and odd inputs before the first ordinary hit.
In particular the ordinary time itself is uniform, including targets
that can be skipped by a shortcut step.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean
open scoped Classical

/-- We use varying representatives throughout. No equidistribution in a
growing modulus is required or asserted. -/
def Uniform (P : ℕ → Prop) (c : ℕ → ℕ) (h : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ j : ℕ → ℕ,
    Tendsto (fun N => (count (fun n => P n ∧ c n ≡ j N [MOD d]) N : ℝ)/N)
      atTop (𝓝 (h/d))

def Joint (P : ℕ → Prop) (c w : ℕ → ℕ) (h : ℝ) : Prop :=
  ∀ {d e : ℕ}, 0 < d → 0 < e → ∀ j k : ℕ → ℕ,
    Tendsto (fun N => (count (fun n => P n ∧ c n ≡ j N [MOD d] ∧ w n ≡ k N [MOD e]) N : ℝ)/N)
      atTop (𝓝 (h/(d*e)))

theorem split_flag (P : ℕ → Prop) (n a : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range d, flag (fun x => P x ∧ a ≡ i [MOD d]) n) = flag P n := by
  rw [sum_eq_single_of_mem (a%d) (mem_range.mpr (Nat.mod_lt _ hd))]
  · simp [flag, Nat.ModEq]
  · intro i hi hi'
    have hn : ¬ a ≡ i [MOD d] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
      exact Ne.symm hi'
    simp [flag, hn]

theorem joint_of_steps {P : ℕ → Prop} {h : ℝ} (hp : HasDensity P h)
    (c w : ℕ → ℕ) (B : ℕ) (hi : ∀ n ≥ B, P n ↔ P (shortcut n))
    (hc : ∀ n ≥ B, P n → c n = c (shortcut n) + 1)
    (hw : ∀ n ≥ B, P n → w n = w (shortcut n) + n%2) :
    Joint P c w h := by
  intro d e hd he j k
  let F (a b n : ℕ) := P n ∧ c n ≡ a [MOD d] ∧ w n ≡ b [MOD e]
  refine joint_count (B := B) hd he P F ?_ ?_ ?_ ?_ hp j k
  · intro a b n hn
    unfold F
    rw [← hi n hn, and_congr_right_iff]
    intro hP
    rw [hc n hn hP, hw n hn hP,
      Nat.ModEq.add_iff_right (Nat.ModEq.refl 1),
      Nat.ModEq.add_iff_right (Nat.ModEq.refl (n%2))]
  · intro a b n
    simp [F, Nat.ModEq]
  · intro a b n
    simp [F, Nat.ModEq]
  · intro n _
    refine (sum_congr rfl ?_).trans (split_flag P n (c n) hd)
    intro a _
    rw [sum_eq_single_of_mem (w n%e) (mem_range.mpr (Nat.mod_lt _ he))]
    · by_cases hQ : 0 < n ∧ P n ∧ c n%d = a%d <;> simp [flag, F, Nat.ModEq, hQ]
    · intro i hi hi'
      have hn : ¬ w n ≡ i [MOD e] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
        exact Ne.symm hi'
      simp [flag, F, hn]

theorem Joint.fst {P : ℕ → Prop} {c w : ℕ → ℕ} {h : ℝ} (hj : Joint P c w h) :
    Uniform P c h := by
  intro d hd j
  simpa [Nat.ModEq, Nat.mod_one] using hj hd (show 0 < 1 by decide) j (fun _ => 0)

theorem Joint.snd {P : ℕ → Prop} {c w : ℕ → ℕ} {h : ℝ} (hj : Joint P c w h) :
    Uniform P w h := by
  intro d hd j
  simpa [Nat.ModEq, Nat.mod_one] using hj (show 0 < 1 by decide) hd (fun _ => 0) j

theorem count_as_sum (P : ℕ → Prop) (N : ℕ) :
    (count P N : ℝ) = ∑ n ∈ range (N+1), flag P n := by
  have he : ((range (N+1)).filter fun n => 0 < n ∧ P n) = anchors P N := by
    ext n
    simp only [mem_filter, mem_range, mem_anchors, Nat.lt_succ_iff]
    exact and_left_comm
  unfold flag count
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]

theorem split_sum (P : ℕ → Prop) (c w : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (N j : ℕ) :
    (∑ i ∈ range d, (count (fun n => P n ∧ c n ≡ j+d-i [MOD d] ∧ w n ≡ i [MOD d]) N : ℝ)) =
      (count (fun n => P n ∧ c n + w n ≡ j [MOD d]) N : ℝ) := by
  simp only [count_as_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_eq_single_of_mem (w n%d) (mem_range.mpr (Nat.mod_lt _ hd))]
  · have he : c n ≡ j+d-w n%d [MOD d] ↔ c n + w n ≡ j [MOD d] := by
      have hl : w n%d ≤ j+d := by have := Nat.mod_lt (w n) hd; omega
      rw [← Nat.ModEq.add_iff_right (Nat.ModEq.refl (n:=d) (w n%d)),
        Nat.sub_add_cancel hl]
      simp [Nat.ModEq, Nat.add_mod_mod]
    simp [flag, he, show w n ≡ w n%d [MOD d] by simp [Nat.ModEq]]
  · intro i hi hi'
    have hn : ¬ w n ≡ i [MOD d] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
      exact Ne.symm hi'
    simp [flag, hn]

theorem Joint.add {P : ℕ → Prop} {c w : ℕ → ℕ} {h : ℝ} (hj : Joint P c w h) :
    Uniform P (fun n => c n + w n) h := by
  intro d hd j
  have ht := tendsto_finsetSum (range d) (fun i _ =>
    hj hd hd (fun N => j N+d-i) (fun _ => i))
  simp only [← Finset.sum_div, split_sum P c w hd, sum_const, card_range, nsmul_eq_mul] at ht
  have he : (d : ℝ) * h / (d*d) = h/d := by
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    field_simp
  rwa [he] at ht

/-- All first shortcut hits, including targets off any cycle. -/
theorem shortcut_joint {t : ℕ} {h : ℝ} (hp : HasDensity (ReachesShortcut t) h) :
    Joint (ReachesShortcut t) (shortcutVisit t) (oddVisit t) h := by
  exact joint_of_steps hp _ _ (t+1)
    (fun n hn => reachesShortcut_step _ _ (by omega))
    (fun n hn => shortcutVisit_step _ _ hn)
    (fun n hn => oddVisit_step _ _ hn)

/-- Count odd inputs to the ordinary map, before any shortcuts are taken. -/
def ordinaryOdd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => ordinaryOdd k (collatz n) + n%2

noncomputable def oddDepartures (t n : ℕ) := ordinaryOdd (visit t n) n

noncomputable def evenDepartures (t n : ℕ) := visit t n - oddDepartures t n

theorem departures_le (t n : ℕ) : oddDepartures t n ≤ visit t n := by
  suffices ∀ k x, ordinaryOdd k x ≤ k from this _ _
  intro k
  induction k with
  | zero => simp [ordinaryOdd]
  | succ k ih =>
    intro x
    have := ih (collatz x)
    rw [ordinaryOdd]
    omega

theorem departures_sum (t n : ℕ) : evenDepartures t n + oddDepartures t n = visit t n :=
  Nat.sub_add_cancel (departures_le t n)

theorem odd_step {n t : ℕ} (hn : t < n) (h : ReachesTarget t n) :
    oddDepartures t n = oddDepartures t (shortcut n) + n%2 := by
  unfold oddDepartures
  rw [visit_step _ _ hn h]
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · have hc : collatz n = shortcut n := by simp [collatz, shortcut, he]
    rw [he, add_zero, ordinaryOdd, hc]
    simp [he]
  · have he' : collatz n % 2 = 0 := by
      simp [collatz, he]
      omega
    rw [he, ← add_assoc, ordinaryOdd, ordinaryOdd, shortcut_eq_two_steps (by omega),
      he', add_zero, he]

theorem even_step {n t : ℕ} (hn : t < n) (h : ReachesTarget t n) :
    evenDepartures t n = evenDepartures t (shortcut n) + 1 := by
  have h₁ := departures_sum t n
  have h₂ := departures_sum t (shortcut n)
  rw [odd_step hn h, visit_step _ _ hn h] at h₁
  omega

/-- For targets possibly skipped by shortcuts we count the even and
odd departures up to the actual first ordinary visit. -/
theorem ordinary_joint {t : ℕ} {h : ℝ} (hp : HasDensity (ReachesTarget t) h) :
    Joint (ReachesTarget t) (evenDepartures t) (oddDepartures t) h := by
  exact joint_of_steps hp _ _ (t+1) (fun n hn => reachesTarget_step _ _ hn)
    (fun _ hn => even_step hn) (fun _ hn => odd_step hn)

theorem ordinary_uniform {t : ℕ} {h : ℝ} (hp : HasDensity (ReachesTarget t) h) :
    Uniform (ReachesTarget t) (visit t) h := by
  intro d hd j
  simpa only [departures_sum] using Joint.add (ordinary_joint hp) hd j

end Collatz.Phase
