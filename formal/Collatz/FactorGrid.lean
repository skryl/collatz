import Collatz.FactorTest
import Mathlib.Tactic.Ring

/-!
# From the finite grid to every prime power

The numerator and denominator floors are bounded on each cell. The
index A is treated separately, allowing the two Padé degrees to vary
while keeping an exact test of length H.
-/

namespace Collatz.Barrier.Strong.Factor

open Nat

private theorem split_floor {d : ℕ} (hd : 0 < d) (t l : ℕ) :
    t*l/d = t*(l/d) + t*(l%d)/d := by
  calc
    _ = (t*(l%d)+d*(t*(l/d)))/d := by
      rw [← Nat.mul_left_comm t d, ← Nat.mul_add, Nat.mod_add_div]
    _ = _ := by rw [Nat.add_mul_div_left _ _ hd, Nat.add_comm]

private theorem split_floors {d : ℕ} (hd : 0 < d) (P : List ℕ) (l : ℕ) :
    floors P l d = P.sum*(l/d) + floors P (l%d) d := by
  induction P with
  | nil => simp [floors]
  | cons t ts ih =>
    rw [floors, split_floor hd, ih, List.sum_cons, floors, Nat.add_mul]
    omega

private theorem partial_floor {H t u d : ℕ} (hH : 0 < H) (ht : 0 < t) (hd : 0 < d) :
    t*(H*u/d)/H ≤ t*u/d ∧ t*u/d ≤ (t*(H*u/d+1)-1)/H := by
  have h₁ : t*(H*u/d) ≤ t*u/d*H + (H-1) := by
    have he : t*(H*u/d)*d < (t*u/d+1)*H*d := by
      calc
        _ = (H*u/d*d)*t := by ring
        _ ≤ H*u*t := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = (t*u)*H := by ring
        _ < ((t*u/d+1)*d)*H := Nat.mul_lt_mul_of_pos_right ((Nat.div_lt_iff_lt_mul hd).mp (by omega)) hH
        _ = _ := by ring
    have := Nat.lt_of_mul_lt_mul_right he
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  constructor
  · rw [Nat.div_le_iff_le_mul_add_pred hH, Nat.mul_comm H (t*u/d)]; exact h₁
  · rw [Nat.le_div_iff_mul_le hH]
    have he : t*u/d*H*d < t*(H*u/d+1)*d := by
      calc
        _ = t*u/d*d*H := by ring
        _ ≤ t*u*H := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = H*u*t := by ring
        _ < ((H*u/d+1)*d)*t := Nat.mul_lt_mul_of_pos_right ((Nat.div_lt_iff_lt_mul hd).mp (by omega)) ht
        _ = _ := by ring
    have := Nat.lt_of_mul_lt_mul_right he
    omega

private theorem partial_floors {H u d : ℕ} (hH : 0 < H) (hd : 0 < d)
    {P : List ℕ} (hp : ∀ t ∈ P, 0 < t ∧ t ≤ H) :
    floors P (H*u/d) H ≤ floors P u d ∧ floors P u d ≤ highFloors P (H*u/d) H := by
  induction P with
  | nil => simp [floors, highFloors]
  | cons t ts ih =>
    obtain ⟨hl, hh⟩ := partial_floor (u := u) hH (hp t (by simp)).1 hd
    obtain ⟨hl', hh'⟩ := ih (fun s hs => hp s (by simp [hs]))
    exact ⟨Nat.add_le_add hl hl', Nat.add_le_add hh hh'⟩

/-- A positive term of the quotient forces the two carries of the
three summands A, A and H-2A at the given modulus. -/
private theorem two_carries {H A d u : ℕ} (hA : 2*A < H) (hd : 0 < d) :
    H*u/d ≤ 2*(A*u/d) + (H-2*A)*u/d + 1 +
      (if H*u%d+d < 2*(A*u%d) then 1 else 0) := by
  have he : H*u/d*d = (2*(A*u/d) + (H-2*A)*u/d)*d +
      2*(A*u%d) + ((H-2*A)*u%d) - H*u%d := by
    have ht : H*u = 2*(A*u) + (H-2*A)*u := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_sub_of_le hA.le]
    have hu := Nat.div_add_mod (H*u) d
    have hv := Nat.div_add_mod (A*u) d
    have hw := Nat.div_add_mod ((H-2*A)*u) d
    rw [Nat.mul_comm d] at hu hv hw
    rw [Nat.add_mul, Nat.mul_assoc 2]
    omega
  have hm := Nat.mod_lt (A*u) hd
  have hn := Nat.mod_lt ((H-2*A)*u) hd
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul _ 1, Nat.one_mul]
  split <;> simp only [Nat.one_mul, Nat.zero_mul] <;> omega

variable {H A D J S L : ℕ} {P Q : List ℕ}

theorem Certificate.floor_bound (h : Certificate H A D J S L P Q) (l : ℕ)
    {d : ℕ} (hd : 0 < d) :
    floors P l d ≤ floors (A::Q) l d +
      (if H*l%d+d < 2*(A*l%d) then 1 else 0) := by
  have hA := h.hH
  have hH : 0 < H := by omega
  have hi : H*(l%d)/d < H := by
    rw [Nat.div_lt_iff_lt_mul hd]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hd) hH
  have hf := grid_test h.check _ hi
  unfold test at hf
  have hu := (partial_floor (u := l%d) hH h.hA hd).1
  have hv := (partial_floor (u := l%d) hH (Nat.sub_pos_of_lt hA) hd).2
  have hw := two_carries (u := l%d) hA hd
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod] at hw
  have hp := (partial_floors (u := l%d) hH hd h.hp).2
  have hq := (partial_floors (u := l%d) hH hd h.hq).1
  rw [split_floors hd P, split_floors hd (A::Q), List.sum_cons, h.sumP, h.sumQ, floors]
  omega

end Collatz.Barrier.Strong.Factor
