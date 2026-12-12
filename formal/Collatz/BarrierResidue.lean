import Collatz.DigitParity
import Mathlib.Data.Fintype.OfMap

/-!
# The residue contributed by one parity block
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- Numerator of the additive term in the affine iterate. -/
def offset (u x : ℕ) : ℕ := 2^u * shortcut^[u] x - 3^oddInputs u x * x

theorem offset_eq (u x : ℕ) :
    3^oddInputs u x * x + offset u x = 2^u * shortcut^[u] x :=
  Nat.add_sub_of_le (Digit.homogeneous_le _ _)

theorem odd_mod (u x : ℕ) : oddInputs u (x % 2^u) = oddInputs u x := by
  have h := oddInputs_lift u (x % 2^u) (x / 2^u)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem offset_mod (u x : ℕ) : offset u (x % 2^u) = offset u x := by
  suffices ∀ y z, offset u y = offset u (y + 2^u*z) by
    simpa only [Nat.mod_add_div] using this (x % 2^u) (x / 2^u)
  intro y z
  apply Nat.add_left_cancel (n := 3^oddInputs u (y+2^u*z) * (y+2^u*z))
  rw [offset_eq u (y+2^u*z), shortcut_lift, oddInputs_lift]
  linear_combination offset_eq u y

theorem coprime (r s : ℕ) : (2^r).Coprime (3^s) :=
  Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))

private theorem exists_src (r s d : ℕ) :
    ∃ z : ℕ, z < 2^r ∧ (2:ℕ)^r ∣ 3^s*z + d := by
  let f : Fin (2^r) → Fin (2^r) :=
    fun z => ⟨(3^s*z.val+d) % 2^r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩
  have h : Injective f := by
    intro x y hxy
    have he : 3^s*x.val+d ≡ 3^s*y.val+d [MOD 2^r] := congrArg Fin.val hxy
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (coprime r s)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl d) he)).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective h ⟨0, Nat.two_pow_pos _⟩
  exact ⟨z.val, z.isLt, Nat.dvd_of_mod_eq_zero (congrArg Fin.val hz)⟩

/-- The representative solving the congruence for one contribution. -/
noncomputable def src (r s d : ℕ) : ℕ := (exists_src r s d).choose

theorem src_lt (r s d : ℕ) : src r s d < 2^r := (exists_src r s d).choose_spec.1

theorem src_dvd (r s d : ℕ) : 2^r ∣ 3^s * src r s d + d :=
  (exists_src r s d).choose_spec.2

/-- Rounded block contribution for r remaining bits at precision P. -/
noncomputable def high (P r s u x : ℕ) : ℕ := src r s (offset u x) / 2^(r-P)

/-- Candidate residues at fixed count and with controlled numerator. -/
def slab (P u t : ℕ) : Finset ℕ :=
  (range (2^u)).filter fun x => oddInputs u x = t ∧ offset u x ≤ 2^(P-16)

/-- Residues allowed by a balanced collision of rounded contributions. -/
def ListOK (J : Finset ℤ) (P r s u t : ℕ) : Prop :=
  ∀ x ∈ slab P u t, ∀ y ∈ slab P u t, ∀ z ∈ slab P u t, ∀ w ∈ slab P u t,
    high P r s u x + high P r s u w = high P r s u y + high P r s u z →
    ∃ j ∈ J, ((x:ℤ)-y-z+w-j) % 2^u = 0

/-- The last block has no restriction on the size of the offset. -/
def ending (P e : ℕ) : Finset ℕ :=
  (range (2^P)).filter fun x => oddInputs P x = e

end Collatz.Barrier
