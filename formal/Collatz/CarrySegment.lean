import Collatz.CarryCoin
import Collatz.CarryReturn

/-!
# Concatenated return blocks

The starting residue and the fresh bit string determine the entire
word. Its length, total and one signed numerator suffice to decode the
string. The formulas also cover a segment of length zero.
-/

namespace Collatz.Carry

noncomputable section
namespace Return

def segment (n : ℕ) : ∀ r, ℕ → Bits r → List ℕ
  | 0, _, _ => []
  | r+1, z, t => word n z t.1 ++ segment n r (child n z t.1) t.2

theorem segment_pos (n r z : ℕ) (t : Bits r) : Positive (segment n r z t) := by
  induction r generalizing z with
  | zero => exact positive_nil
  | succ r ih => exact positive_append.mpr ⟨word_pos _ _ _, ih _ _⟩

theorem segment_length (n r z : ℕ) (t : Bits r) :
    (segment n r z t).length = (n+1)*r := by
  induction r generalizing z with
  | zero => simp [segment]
  | succ r ih =>
    rw [segment, List.length_append, word_length, ih, Nat.mul_succ, add_comm]

theorem segment_cost (n r z : ℕ) (t : Bits r) :
    (segment n r z t).sum ≤ (4*n+12)*r := by
  induction r generalizing z with
  | zero => simp [segment]
  | succ r ih =>
    rw [segment, List.sum_append, Nat.mul_succ, add_comm]
    exact add_le_add (ih _ _) ((word_cost _ _ _).trans (toll_le _ _))

theorem segment_affine (n r z : ℕ) (t : Bits r) :
    2 ^ (segment n r z t).sum * (3*z+2) =
      radix n ^ r * (3*play (child n) r z t+2) + code (segment n r z t) := by
  induction r generalizing z with
  | zero => simp [segment, play]
  | succ r ih =>
    rw [segment, List.sum_append, add_comm (word n z t.1).sum, pow_add,
      mul_assoc, word_affine, code_append, word_length, play, pow_succ']
    unfold radix at *
    linear_combination 3 ^ (n+1) * ih (child n z t.1) t.2

theorem segment_add (n r z k : ℕ) (t : Bits r) :
    segment n r (z + radix n ^ r * k) t = segment n r z t := by
  induction r generalizing z k with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_assoc, segment, word_add, child_add, segment]
    rw [mul_left_comm (2 ^ _), ih]

theorem segment_injective (n r z : ℕ) : Function.Injective (segment n r z) := by
  induction r generalizing z with
  | zero =>
    intro t u _
    cases t; cases u; rfl
  | succ r ih =>
    rintro ⟨a, t⟩ ⟨b, u⟩ h
    simp only [segment] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h ((word_length _ _ _).trans (word_length _ _ _).symm)
    obtain rfl := word_injective n z h₁
    obtain rfl := ih _ h₂
    rfl

/-- Integer numerator of the shift in the compressed coordinate. -/
def offset (n r z : ℕ) (t : Bits r) : ℤ :=
  (radix n : ℤ) ^ r * play (child n) r z t - 2 ^ (segment n r z t).sum * z

theorem offset_eq (n r z : ℕ) (t : Bits r) :
    3 * offset n r z t =
      2 * 2 ^ (segment n r z t).sum - 2 * (radix n : ℤ) ^ r - code (segment n r z t) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (segment_affine n r z t)
  push_cast at h
  unfold offset
  linear_combination -h

theorem segment_mod (n r z : ℕ) (t : Bits r) :
    segment n r (z % radix n ^ r) t = segment n r z t := by
  have h := segment_add n r (z % radix n ^ r) (z / radix n ^ r) t
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem offset_mod (n r z : ℕ) (t : Bits r) :
    offset n r (z % radix n ^ r) t = offset n r z t := by
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [offset_eq, offset_eq, segment_mod]

theorem decode {n r z : ℕ} {t u : Bits r}
    (hs : (segment n r z t).sum = (segment n r z u).sum)
    (ho : offset n r z t = offset n r z u) : t = u := by
  apply segment_injective n r z
  apply code_injective (segment_pos _ _ _ _) (segment_pos _ _ _ _)
      ((segment_length _ _ _ _).trans (segment_length _ _ _ _).symm) hs
  have ht := offset_eq n r z t
  rw [ho, hs, offset_eq] at ht
  omega

private theorem bound_aux {u v w : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : w ≤ u*v)
    {y : ℤ} (h : 3*y = 2*v - 2*u - w) : |y| ≤ (u:ℤ)*v := by
  have h₁ : u ≤ u*v := (mul_one u).symm.le.trans (Nat.mul_le_mul_left u hv)
  have h₂ : v ≤ u*v := (one_mul v).symm.le.trans (Nat.mul_le_mul_right v hu)
  rw [← Nat.cast_mul]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem offset_bound (n r z : ℕ) (t : Bits r) (hr : 0 < r) :
    2 * |offset n r z t| < (radix n : ℤ)^((4*n+14)*r) := by
  have hq := radix_ge n
  have hu : 3 ≤ radix n ^ r := hq.trans (Nat.le_self_pow (by omega) _)
  have hw := code_le (segment n r z t)
  rw [segment_length, pow_mul] at hw
  have h : |offset n r z t| ≤ ((radix n ^ r : ℕ) : ℤ) * (↑(2^(segment n r z t).sum : ℕ)) := by
    apply bound_aux (u := radix n ^ r) (v := 2^(segment n r z t).sum) (by omega)
      (Nat.one_le_pow _ _ (by decide)) hw
    push_cast
    exact offset_eq _ _ _ _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by decide))
  have hb : 2^(segment n r z t).sum ≤ radix n ^ ((4*n+12)*r) :=
    (Nat.pow_le_pow_left (show 2 ≤ radix n by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (segment_cost _ _ _ _))
  have hk : (4*n+14)*r = r + (r + (4*n+12)*r) := by ring
  rw [hk, pow_add, pow_add]
  exact_mod_cast Nat.mul_lt_mul_of_lt_of_le (show 2 < radix n ^ r by omega)
    (Nat.mul_le_mul_left _ hb) (by positivity)

end Return
end

end Collatz.Carry
