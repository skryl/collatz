import Collatz.Descent

/-!
# Counting near reconstructions in an octave

The relative error is at most one quarter at ranks at least eight.
A factor of three between two candidate slopes then cannot be offset
by the variation of the source within the octave.
-/

namespace Collatz.Descent

open Finset

private theorem error_le {q : ℕ} (hq : 8 ≤ q) : 4 * (4 * (q + 1)) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q _ ih =>
    rw [pow_succ]
    omega

private theorem near_lower {q n t v s : ℕ} (hq : 8 ≤ q) (h : Near q n t v s) :
    3 * (2 ^ t * v) ≤ 4 * (3 ^ s * n) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) ^ q by positivity)
  have he := Nat.mul_le_mul_right (2 ^ t * v) (error_le hq)
  linarith only [he, h.2]

private theorem slope_le {q r n m t v s u : ℕ} (hq : 8 ≤ q) (hr : q ≤ r)
    (hn : n ∈ octave r) (hm : m ∈ octave r)
    (hs : Near q n t v s) (hu : Near q m t v u) : s ≤ u := by
  by_contra! h
  have hp : 3 ^ (u + 1) ≤ (3 : ℕ) ^ s := Nat.pow_le_pow_right (by decide) h
  have hnum : 9 * n ≤ 4 * m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (3 : ℕ) ^ u by positivity)
    calc
      3 ^ u * (9 * n) = 3 * (3 ^ (u + 1) * n) := by ring
      _ ≤ 3 * (3 ^ s * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hp)
      _ ≤ 3 * (2 ^ t * v) := Nat.mul_le_mul_left _ hs.1
      _ ≤ 4 * (3 ^ u * m) := near_lower hq hu
      _ = 3 ^ u * (4 * m) := by ring
  have hn' := (mem_Ioc.mp hn).1
  have hm' := (mem_Ioc.mp hm).2
  have hr' : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  omega

private theorem fiber_span {r q t v n m : ℕ} (hq : 8 ≤ q) (hr : q ≤ r)
    (hn : n ∈ fiber r q t v) (hm : m ∈ fiber r q t v) :
    m ≤ n + 8 * (q + 1) * 2 ^ (r - q) := by
  classical
  obtain ⟨hn', s, hs⟩ := mem_filter.mp hn
  obtain ⟨hm', u, hu⟩ := mem_filter.mp hm
  have he := Nat.le_antisymm (slope_le hq hr hn' hm' hs hu) (slope_le hq hr hm' hn' hu hs)
  subst u
  have ht : 2 ^ t * v ≤ 2 * (3 ^ s * 2 ^ r) := by
    have hlo := near_lower hq hs
    have hhi := Nat.mul_le_mul_left ((3 : ℕ) ^ s) (mem_Ioc.mp hn').2
    omega
  have hr' : (2 : ℕ) ^ r = 2 ^ q * 2 ^ (r - q) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) ^ q * 3 ^ s by positivity)
  calc
    2 ^ q * 3 ^ s * m = 2 ^ q * (3 ^ s * m) := mul_assoc _ _ _
    _ ≤ 2 ^ q * (2 ^ t * v) := Nat.mul_le_mul_left _ hu.1
    _ ≤ 2 ^ q * (3 ^ s * n) + 4 * (q + 1) * (2 ^ t * v) := hs.2
    _ ≤ 2 ^ q * (3 ^ s * n) + 4 * (q + 1) * (2 * (3 ^ s * 2 ^ r)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
    _ = 2 ^ q * 3 ^ s * (n + 8 * (q + 1) * 2 ^ (r - q)) := by rw [hr']; ring

/-- Count the possible sources in an octave at fixed time and landing point. -/
theorem fiber_card {r q : ℕ} (hq : 8 ≤ q) (hr : q ≤ r) (t v : ℕ) :
    (fiber r q t v).card ≤ 16 * (q + 1) * 2 ^ (r - q) := by
  by_cases h : (fiber r q t v).Nonempty
  · let n := (fiber r q t v).min' h
    have hn : n ∈ fiber r q t v := min'_mem _ h
    have hsub : fiber r q t v ⊆ Icc n (n + 8 * (q + 1) * 2 ^ (r - q)) := by
      intro m hm
      exact mem_Icc.mpr ⟨min'_le _ _ hm, fiber_span hq hr hn hm⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    have hp : 0 < (q + 1) * 2 ^ (r - q) := by positivity
    rw [mul_assoc 8, mul_assoc 16]
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end Collatz.Descent
