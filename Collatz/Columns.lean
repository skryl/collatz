import Collatz.Drift

/-!
Flatten the input index across the cut after k binary digits. Each row
of the resulting survival matrix is an initial interval of high parts.
In particular, arbitrarily many unread bits do not require arbitrarily
many distinct columns.
-/
namespace Collatz

def column (k q r : Nat) := weight (r+2^k*q) k

theorem lift_prefix {j k : Nat} (hj : j ≤ k) (r q : Nat) :
    odds (r+2^k*q) j = odds r j ∧
    orbit (r+2^k*q) j = orbit r j + 3^(odds r j)*(2^(k-j)*q) := by
  have e : 2^k * q = 2^j * (2^(k-j)*q) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hj]
  rw [e]
  exact (lift _ _ _).2

theorem safe_lift (r k q : Nat) :
    Safe (r+2^k*q) k ↔ Safe r k := by
  constructor
  · intro h j hj
    have := h j hj
    rwa [(lift_prefix hj r q).1] at this
  · intro h j hj
    rw [(lift_prefix hj r q).1]
    exact h j hj

theorem alive_lower {n q k : Nat} (h : Alive (n+2^k*q) k) : Alive n k := by
  intro j hj
  by_cases e : 2^j ≤ 3^(odds n j)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    rw [affine]
    exact Nat.le_trans (Nat.mul_le_mul_right _ e) (Nat.le_add_right _ _)
  have a := h j hj
  rw [(lift_prefix hj n q).2] at a
  have b := Nat.mul_le_mul_right (2^(k-j)*q) (Nat.le_of_not_ge e)
  rw [← Nat.mul_assoc (2^j), ← Nat.pow_add, Nat.add_sub_of_le hj] at b
  omega

theorem column_monotone (k r : Nat) {p q : Nat} (h : p ≤ q) :
    column k q r ≤ column k p r := by
  unfold column
  rcases weight_binary (r+2^k*q) k with e|e
  · omega
  · rw [e]
    apply Nat.le_of_eq
    symm
    rw [weight_one]
    rw [weight_one] at e
    apply alive_lower (q := q-p)
    rwa [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le h]

/-- An explicit factorization through at most 1 + ceil(k/3) columns. -/
theorem tail_column {k q : Nat} (hq : k ≤ 3*q) (r : Nat) :
    column k q r = 1 ↔ Safe r k := by
  unfold column
  rw [weight_one, ← safe_lift r k q]
  refine ⟨fun ha => ?_, safe_alive⟩
  apply Classical.byContradiction
  intro hf
  have a := survival_small ha hf
  have b := Nat.mul_le_mul_right (2^k) hq
  rw [Nat.mul_assoc, Nat.mul_comm q] at b
  omega

theorem clipped_column (k q r : Nat) :
    column k q r = column k (min q ((k+2)/3)) r := by
  by_cases h : q ≤ (k+2)/3
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega : (k+2)/3 ≤ q)]
  have e := (tail_column (by omega : k ≤ 3*q) r).trans
    (tail_column (by omega : k ≤ 3*((k+2)/3)) r).symm
  unfold column at *
  have := weight_binary (r+2^k*q) k
  have := weight_binary (r+2^k*((k+2)/3)) k
  omega

/-- A sufficient arithmetic condition for the stronger two-column result. -/
def Gap (k : Nat) : Prop :=
  ∀ t ≤ k, ∀ s ≤ t, 3^s < 2^t → s ≤ 3*(2^t - 3^s)

theorem positive_column {k : Nat} (hg : Gap k) (r : Nat) {q : Nat} (hq : 0 < q) :
    column k q r = 1 ↔ Safe r k := by
  unfold column
  rw [weight_one, ← safe_lift r k q]
  refine ⟨fun ha => ?_, safe_alive⟩
  apply Classical.byContradiction
  intro hf
  obtain ⟨t, ht, hd, he⟩ := survival_obstruction ha hf
  let s := odds (r + 2^k*q) t
  have a : 3^s < r+2^k*q := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have := Nat.mul_le_mul_left (2^k) hq
    unfold s
    omega
  change 3^s < 2^t at hd
  have b := hg t ht s (odds_le _ _) hd
  have c := Nat.mul_lt_mul_of_lt_of_le a b (by omega)
  rw [Nat.mul_comm (3^s) s, Nat.mul_comm _ (3*_), Nat.mul_assoc 3] at c
  exact Nat.not_lt_of_ge he c

end Collatz
