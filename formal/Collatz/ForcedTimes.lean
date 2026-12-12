import Collatz.ForcedScale

/-!
# A simultaneous obstruction for mergers and first arrivals
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- Equality at one time persists for all longer times. -/
private theorem later {f : ℕ → ℕ} {t i x y : ℕ} (hi : i ≤ t)
    (h : f^[i] x = f^[i] y) : f^[t] x = f^[t] y := by
  rw [← Nat.sub_add_cancel hi, iterate_add_apply, iterate_add_apply, h]

private theorem late {f : ℕ → ℕ} (hc : ∀ i : ℕ, f^[i] 1 ≤ 4)
    {t i x : ℕ} (ht : 5 ≤ f^[t] x) (h : f^[i] x = 1) : t < i := by
  by_contra! hi
  rw [← Nat.sub_add_cancel hi, iterate_add_apply, h] at ht
  exact (show ¬ 5 ≤ 4 by decide) (ht.trans (hc _))

private theorem shortcut_small (i : ℕ) : shortcut^[i] 1 ≤ 4 := by
  suffices shortcut^[i] 1 = 1 ∨ shortcut^[i] 1 = 2 by omega
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

private theorem ordinary_small (i : ℕ) : collatz^[i] 1 ≤ 4 := by
  suffices collatz^[i] 1 = 1 ∨ collatz^[i] 1 = 2 ∨ collatz^[i] 1 = 4 by omega
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h|h <;> rw [h] <;> decide

private theorem more_odds {t i x : ℕ} (h : t ≤ i) :
    oddInputs t x ≤ oddInputs i x := by
  rw [← Nat.add_sub_of_le h, oddInputs_add_steps]
  omega

/-- Two starts whose endpoints are still different and off the cycle
at a common shortcut time and a common ordinary time. -/
structure Apart (t j x y : ℕ) : Prop where
  count : oddInputs t x = j
  other : oddInputs t y = j
  split : shortcut^[t] x ≠ shortcut^[t] y
  high : 5 ≤ shortcut^[t] x
  high' : 5 ≤ shortcut^[t] y

theorem Contains.apart {n D t j z H : ℕ} (h : Contains n D t j z H)
    (hz : 5 ≤ z) (hh : 5 ≤ H) :
    ∃ x y : ℕ, n ≤ x ∧ x < n+D ∧ n ≤ y ∧ y < n+D ∧ Apart t j x y := by
  let a := if z%3=0 then z+1 else z
  have h₁ : z ≤ a ∧ a ≤ z+1 ∧ a%3 ≠ 0 := by unfold a; split <;> omega
  obtain ⟨x,hx,hx',_,ht,hc⟩ := h a h₁.1 (by omega) h₁.2.2
  obtain ⟨y,hy,hy',_,ht',hc'⟩ := h (a+3) (by omega) (by omega) (by omega)
  refine ⟨x,y,hx,hx',hy,hy',hc,hc',?_,?_,?_⟩ <;> omega

variable {t j x y : ℕ}

theorem Apart.meet (h : Apart t j x y) {i : ℕ} (hi : shortcut^[i] x = shortcut^[i] y) :
    t < i ∧ j ≤ oddInputs i x := by
  have ht : t < i := lt_of_not_ge fun he => h.split (later he hi)
  exact ⟨ht,h.count ▸ more_odds ht.le⟩

theorem Apart.ordinary (h : Apart t j x y) {i : ℕ} (hi : collatz^[i] x = collatz^[i] y) :
    t+j < i := by
  by_contra! ht
  apply h.split
  rw [← Deadline.exact_time, ← Deadline.exact_time t y, h.count,h.other]
  exact later ht hi

theorem Apart.hit (h : Apart t j x y) {i : ℕ} (hi : shortcut^[i] x = 1) :
    t < i ∧ j ≤ oddInputs i x := by
  have ht := late shortcut_small h.high hi
  exact ⟨ht,h.count ▸ more_odds ht.le⟩

theorem Apart.hit_ordinary (h : Apart t j x y) {i : ℕ} (hi : collatz^[i] x = 1) :
    t+j < i := by
  apply late ordinary_small _ hi
  rw [← h.count,Deadline.exact_time]
  exact h.high

/-- The starts are chosen before the time. Both obstructions hold together. -/
theorem simultaneous :
    ∀ᶠ D : ℕ in atTop, ∀ n : ℕ,
    ∃ x y : ℕ, n ≤ x ∧ x < n+D ∧ n ≤ y ∧ y < n+D ∧ x ≠ y ∧
      (∀ i : ℕ, shortcut^[i] x = shortcut^[i] y ∨ shortcut^[i] x = 1 →
        41.677647*Real.log D < i ∧ 25.385428*Real.log D < oddInputs i x) ∧
      (∀ i : ℕ, collatz^[i] x = collatz^[i] y ∨ collatz^[i] x = 1 →
        67.063075*Real.log D < i) := by
  filter_upwards [explicit_windows 5] with D hd n
  obtain ⟨t,j,h₁,h₂,h₃,hp⟩ := hd
  obtain ⟨z,hz,hw⟩ := hp n
  obtain ⟨x,y,hx,hx',hy,hy',ha⟩ := hw.apart hz le_rfl
  refine ⟨x,y,hx,hx',hy,hy',fun h => ha.split (congrArg (shortcut^[t]) h),?_,?_⟩
  · intro i hi
    obtain ⟨ht,hj⟩ := hi.elim ha.meet ha.hit
    exact ⟨h₁.trans (by exact_mod_cast ht),h₂.trans_le (by exact_mod_cast hj)⟩
  · intro i hi
    have ht := hi.elim ha.ordinary ha.hit_ordinary
    exact h₃.trans (by exact_mod_cast ht)

/-- At a balanced merger every path has the observed count.
The estimate is uniform over all anchors and all admissible times. -/
theorem mergers :
    ∀ᶠ D : ℕ in atTop, ∀ n t : ℕ, BalancedMerger t D n →
      41.677647*Real.log D < t ∧ 25.385428*Real.log D < oddInputs t n ∧
      67.063075*Real.log D < (t:ℝ)+oddInputs t n := by
  filter_upwards [simultaneous] with D hd n t h
  obtain ⟨x,y,hx,hx',hy,hy',_,ha,hb⟩ := hd n
  have atx := h (x-n) (by omega)
  have aty := h (y-n) (by omega)
  rw [Nat.add_sub_of_le hx] at atx
  rw [Nat.add_sub_of_le hy] at aty
  obtain ⟨ht,hj⟩ := ha t (.inl (atx.2.trans aty.2.symm))
  rw [atx.1] at hj
  refine ⟨ht,hj,?_⟩
  have hu := hb (t+oddInputs t n) (.inl (by
    calc
      _ = shortcut^[t] x := by rw [← atx.1,Deadline.exact_time]
      _ = shortcut^[t] y := atx.2.trans aty.2.symm
      _ = _ := by rw [← aty.1, Deadline.exact_time]))
  simpa only [Nat.cast_add] using hu

/-- Even allowing a separate arrival time at each start, the worst
odd count and both worst arrival times must be at least this large. -/
theorem visits :
    ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, ∃ x : ℕ, n ≤ x ∧ x < n+D ∧
      (∀ i : ℕ, shortcut^[i] x = 1 →
        41.677647*Real.log D < i ∧ 25.385428*Real.log D < oddInputs i x) ∧
      (∀ i : ℕ, collatz^[i] x = 1 → 67.063075*Real.log D < i) := by
  filter_upwards [simultaneous] with D hd n
  obtain ⟨x,_,hx,hx',_,_,_,ha,hb⟩ := hd n
  exact ⟨x,hx,hx',fun i h => ha i (.inr h),fun i h => hb i (.inr h)⟩

end Collatz.Carry.Forced
