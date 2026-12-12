import Collatz.Trace
import Collatz.TracePacking

/-!
# Chains of comparable odd states

A chain lies along a single shortcut trajectory. Assuming the ordinary
Collatz conjecture, a shortcut orbit cannot repeat above two. Thus odd
states of a chain in the same binary octave still have distinct images
after as many steps as the lower endpoint has powers of two.
-/

namespace Collatz.Trace

/-- Forward reachability in the shortcut map, allowing time zero. -/
def Precedes (x y : ℕ) : Prop := ∃ k : ℕ, shortcut^[k] x = y

/-- Pairwise comparable finite sets of positive odd units. -/
def Chain (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, Valid x) ∧ ∀ x ∈ A, ∀ y ∈ A, Precedes x y ∨ Precedes y x

theorem Precedes.refl (x : ℕ) : Precedes x x := ⟨0, rfl⟩

theorem Precedes.trans {x y z : ℕ} (h : Precedes x y) (h' : Precedes y z) :
    Precedes x z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

theorem Chain.mono {A B : Finset ℕ} (h : Chain A) (hs : B ⊆ A) : Chain B :=
  ⟨fun x hx => h.1 x (hs hx), fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

private theorem shortcut_halve (a y : ℕ) : shortcut^[a] (2 ^ a * y) = y := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, Function.iterate_succ_apply, shortcut_even, ih]

theorem edge_precedes_pos {x y : ℕ} (hx : Valid x) (he : Edge x y) :
    ∃ k : ℕ, 0 < k ∧ shortcut^[k] x = y := by
  obtain ⟨_ | a, ha, he⟩ := he
  · omega
  refine ⟨a + 1, ha, ?_⟩
  rw [pow_succ', mul_assoc] at he
  rw [Function.iterate_succ_apply,
    show shortcut x = 2 ^ a * y by simp [shortcut, hx.2.1, he], shortcut_halve]

theorem edge_precedes {x y : ℕ} (hx : Valid x) (he : Edge x y) : Precedes x y := by
  obtain ⟨k, _, hk⟩ := edge_precedes_pos hx he
  exact ⟨k, hk⟩

private theorem eventually_le_two {x : ℕ} (h : Reaches x) :
    ∃ t : ℕ, ∀ k ≥ t, shortcut^[k] x ≤ 2 := by
  obtain ⟨t, ht⟩ := (reaches_iff_shortcut x).mp h
  refine ⟨t, fun k hk => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, ht]
  clear hk
  induction l with
  | zero => decide
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    rw [shortcut]
    split <;> omega

/-- A shortcut period would repeat its starting point arbitrarily long
after the first visit to one. -/
theorem high_not_periodic (hc : Conjecture) {x k : ℕ} (hx : 2 < x) (hk : 0 < k)
    (hp : shortcut^[k] x = x) : False := by
  obtain ⟨t, ht⟩ := eventually_le_two (hc x (by omega))
  have h := ht (k * t) (Nat.le_mul_of_pos_left _ hk)
  rw [Function.iterate_mul, Function.iterate_fixed hp] at h
  omega

theorem Precedes.antisymm (hc : Conjecture) {x y : ℕ} (hx : Valid x) (hy : Valid y)
    (h : Precedes x y) (h' : Precedes y x) : x = y := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  by_cases hp : 0 < k + l
  · have h1 : x ≤ 2 := le_of_not_gt fun hgt =>
      high_not_periodic hc hgt (show 0 < l + k by omega)
        (by rw [Function.iterate_add_apply, hk, hl])
    have h2 : y ≤ 2 := le_of_not_gt fun hgt =>
      high_not_periodic hc hgt hp (by rw [Function.iterate_add_apply, hl, hk])
    unfold Valid at hx hy
    omega
  · rw [show k = 0 by omega] at hk
    exact hk

private theorem eq_of_comparable (hc : Conjecture) {n x y : ℕ} (h : Precedes x y)
    (hx : 2 < shortcut^[n] x) (he : shortcut^[n] x = shortcut^[n] y) : x = y := by
  obtain ⟨_ | k, hk⟩ := h
  · exact hk
  · exfalso
    apply high_not_periodic hc hx (Nat.succ_pos k)
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hk, he]

/-- The octave condition keeps the common image of two putative
colliding points strictly above the only possible cycle. -/
theorem chain_inj (hc : Conjecture) {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (ha : Chain A)
    (hr : ∀ x ∈ A, 2 ^ n ≤ x ∧ x < 2 ^ (n + 1)) : Set.InjOn (shortcut^[n]) (A : Set ℕ) := by
  intro x hx y hy he
  rcases ha.2 x hx y hy with h | h
  · exact eq_of_comparable hc h (odd_high n x hn (hr x hx).1 (ha.1 x hx).2.1) he
  · exact (eq_of_comparable hc h (odd_high n y hn (hr y hy).1 (ha.1 y hy).2.1) he.symm).symm

/-- All trajectories from a bounded set of valid points have bounded
union. Consequently sufficiently high targets have no small ancestors. -/
theorem ancestors_escape (hc : Conjecture) (N : ℕ) :
    ∃ B : ℕ, ∀ y > B, ∀ x : ℕ, Valid x → Precedes x y → N ≤ x := by
  induction N with
  | zero => exact ⟨0, fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases hn : Valid N
    · obtain ⟨t, ht⟩ := eventually_le_two (hc N hn.1)
      let C := (Finset.range t).sup (fun k => shortcut^[k] N)
      refine ⟨max B (max C 2), fun y hy x hx he => ?_⟩
      have h := hB y (by omega) x hx he
      suffices x ≠ N by omega
      rintro rfl
      obtain ⟨k, rfl⟩ := he
      by_cases hk : k < t
      · have hle : shortcut^[k] x ≤ C :=
          Finset.le_sup (f := fun j => shortcut^[j] x) (Finset.mem_range.mpr hk)
        omega
      · have := ht k (by omega)
        omega
    · refine ⟨B, fun y hy x hx he => ?_⟩
      have h := hB y hy x hx he
      have : x ≠ N := by rintro rfl; exact hn hx
      omega

end Collatz.Trace
