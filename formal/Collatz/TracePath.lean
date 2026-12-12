import Collatz.Trace

/-!
# Odd paths in the ordinary Collatz orbit

Strip the initial powers of two, then take one odd step and all the
following halvings. The resulting odd state is prime to three, even if
the first odd input was a multiple of three. Repeating this operation
gives a path on the states used in the finite trace test.
-/

namespace Collatz.Trace

/-- One odd step includes at least one halving. -/
theorem edge_growth {x y : ℕ} (h : Edge x y) : 2 * (y + 1) ≤ 3 * (x + 1) := by
  obtain ⟨a, ha, he⟩ := h
  have hp : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have := Nat.mul_le_mul_right y hp
  omega

private theorem halve_pow (a y : ℕ) : collatz^[a] (2 ^ a * y) = y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply]
    simpa [collatz] using ih

/-- An edge out of an odd state consists of one ordinary tripling step
and exactly the exhibited number of ordinary halving steps. -/
theorem edge_iterate {x y : ℕ} (hx : x % 2 = 1) (h : Edge x y) :
    ∃ a : ℕ, 0 < a ∧ 3 * x + 1 = 2 ^ a * y ∧ collatz^[a + 1] x = y := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a, ha, he, ?_⟩
  rw [Function.iterate_succ_apply, show collatz x = 3 * x + 1 by simp [collatz, hx], he]
  exact halve_pow a y

theorem valid_successor {x : ℕ} (hx : x % 2 = 1) : ∃ y, Valid y ∧ Edge x y := by
  obtain ⟨a, y, ho, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3 * x + 1 ≠ 0)
  have hy := Nat.odd_iff.mp ho
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, pow_zero, one_mul] at he
    omega
  have h3 : y % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ 3 * x + 1 := he.symm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
    omega
  exact ⟨y, ⟨ho.pos, hy, h3⟩, a, ha, he⟩

/-- Every positive ordinary orbit contains an infinite path of odd units.
The path is allowed to revisit states. -/
theorem path_on_orbit {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ → ℕ, (∀ i, Valid (p i)) ∧
      (∀ i, ∃ k, collatz^[k] n = p i) ∧ ∀ i, Edge (p i) (p (i + 1)) := by
  let U := {x : ℕ // Valid x ∧ ∃ k, collatz^[k] n = x}
  have step {x : ℕ} (hx : x % 2 = 1) (hr : ∃ k, collatz^[k] n = x) :
      ∃ y : U, Edge x y.1 := by
    obtain ⟨k, hk⟩ := hr
    obtain ⟨y, hy, he⟩ := valid_successor hx
    obtain ⟨a, _, _, ha⟩ := edge_iterate hx he
    exact ⟨⟨y, hy, a + 1 + k, by rw [Function.iterate_add_apply, hk, ha]⟩, he⟩
  obtain ⟨b, x, hx, hb⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨start, _⟩ := step (Nat.odd_iff.mp hx) ⟨b, by rw [hb, halve_pow]⟩
  have hs (u : U) : ∃ v : U, Edge u.1 v.1 := step u.2.1.2.1 u.2.2
  let f : U → U := fun u => Classical.choose (hs u)
  refine ⟨fun i => (f^[i] start).1, fun i => (f^[i] start).2.1,
    fun i => (f^[i] start).2.2, ?_⟩
  intro i
  change Edge (f^[i] start).1 (f^[i + 1] start).1
  rw [Function.iterate_succ_apply']
  exact Classical.choose_spec (hs (f^[i] start))

/-- A failure of the ordinary conjecture yields a path entirely within
the failing odd states prime to three. -/
theorem path_of_failure {n : ℕ} (hn : 0 < n) (hf : Fails n) :
    ∃ p : ℕ → ℕ, (∀ i, Valid (p i)) ∧ (∀ i, Fails (p i)) ∧
      ∀ i, Edge (p i) (p (i + 1)) := by
  obtain ⟨p, hp, hr, he⟩ := path_on_orbit hn
  refine ⟨p, hp, ?_, he⟩
  intro i h
  obtain ⟨k, hk⟩ := hr i
  exact hf (reaches_of_iterate (k := k) (hk.symm ▸ h))

end Collatz.Trace
