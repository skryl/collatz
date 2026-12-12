import Collatz.ForcedTable

/-!
# Units forced inside an interval by a uniform numerator bound
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- An exact interior condition. No rounding of the interval endpoints
or comparison of real powers is needed. -/
theorem Near.locate {j t m y n D : ℕ} (h : Near j t m y)
    (hl : 3^j*n + 2^m ≤ 2^t*y) (hr : 2^t*y ≤ 3^j*(n+D)) :
    ∃ x : ℕ, n < x ∧ x ≤ n+D ∧ x%3 ≠ 0 ∧ shortcut^[t] x = y ∧ oddInputs t x = j := by
  obtain ⟨x,hx,ht,hj,he⟩ := h
  have ha := Barrier.offset_eq t x
  rw [hj,ht] at ha
  refine ⟨x,?_,?_,hx,ht,hj⟩
  · exact lt_of_mul_lt_mul_left (show 3^j*n < 3^j*x by omega) (Nat.zero_le _)
  · exact le_of_mul_le_mul_left (show 3^j*x ≤ 3^j*(n+D) by omega) (by positivity)

theorem Near.propagate {j t m y n D : ℕ} (h : Near j t m y)
    (hl : 3^j*n + 2^m ≤ 2^t*y) (hr : 2^t*y ≤ 3^j*(n+D))
    (hf : Misses D (n+1)) : Fails y := by
  obtain ⟨x,hx,hx',_,he,_⟩ := h.locate hl hr
  rw [← he, fails_shortcut_iterate]
  have hh := hf (x-(n+1)) (by omega)
  rwa [Nat.add_sub_of_le hx] at hh

/-- The failed window determines the label of all the units in a
lattice interval, simultaneously for every j and t in range. -/
theorem propagate {n D : ℕ} (hf : Misses D (n+1)) (j t y : ℕ)
    (ht : bitsNeeded j ≤ t) (hu : y%3 ≠ 0)
    (hl : 3^j*n + 2^bitsNeeded j ≤ 2^t*y) (hr : 2^t*y ≤ 3^j*(n+D)) :
    Fails y := ((bits_test j).later ht y hu).propagate hl hr hf

/-- The bit budget may come from a successful finite check. -/
theorem propagate_checked {n D j t y m : ℕ} (hf : Misses D (n+1))
    (ht : m ≤ t) (hc : check j m = true) (hu : y%3 ≠ 0)
    (hl : 3^j*n + 2^m ≤ 2^t*y) (hr : 2^t*y ≤ 3^j*(n+D)) :
    Fails y :=
  (((bits_iff _ _).mp ((check_iff _ _).mp hc)).later ht y hu).propagate hl hr hf

end Collatz.Carry.Forced
