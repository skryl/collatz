import Collatz.CarryDigit

/-! # Affine invariance of the continuation score on ternary windows -/

namespace Collatz.Carry

open Finset
noncomputable section

variable {N q : ℕ} [NeZero N] [NeZero q]

omit [NeZero N] [NeZero q] in
theorem lower_digits (x : ZMod N) (i : ℕ) :
    x.val % q^i = ∑ j ∈ range i, q^j * (digit q j x).val := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [sum_range_succ, ← ih, digit, ZMod.val_natCast, pow_succ]
    nth_rw 1 [← Nat.mod_add_div (x.val % (q^i*q)) (q^i)]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (q^i) q), Nat.mod_mul_right_div_self]

theorem affine_digit (i a : ℕ) (hd : q^(i+1) ∣ N) (x b : ZMod N) :
    digit q i ((a : ZMod N)*x+b) =
      digit q i ((a : ZMod N)*(↑(x.val % q^i) : ZMod N)+b) + (a : ZMod q)*digit q i x := by
  have hx : (a : ZMod N)*x+b =
      (a : ZMod N)*(↑(x.val % q^i) : ZMod N)+b + (↑((a * (x.val/q^i))*q^i) : ZMod N) := by
    have hz := congrArg (fun z : ℕ => (z : ZMod N)) (Nat.mod_add_div' x.val (q^i))
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hz
    simp only [Nat.cast_pow] at hz
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, add_right_comm, mul_assoc (a:ZMod N),
        ← mul_add, hz]
  rw [hx, digit_move _ _ _ hd, Nat.cast_mul]
  rfl

theorem value_affine (k a : ℕ) (hd : q^k ∣ N) (ha : Nat.Coprime a q)
    (b : ZMod N) (p : ZMod N → ℝ) :
    value (fun j x => digit q j ((a:ZMod N)*x+b)) k 0 p = value (digit q) k 0 p := by
  symm
  apply value_perm
  intro i hi w
  let z : ℕ := ∑ j ∈ range i, q^j * (w j).val
  let u : ZMod q := digit q i ((a:ZMod N)*(↑z : ZMod N)+b)
  let φ := (ZMod.unitOfCoprime a ha).mulLeft.trans (Equiv.addLeft u)
  refine ⟨φ, fun x _ hx => ?_⟩
  have hz : x.val % q^i = z :=
    (lower_digits x i).trans (sum_congr rfl fun j hj => by
      simpa only [Nat.zero_add] using congrArg (fun v : ZMod q => q^j * v.val)
        (hx j (mem_range.mp hj)))
  simp only [Nat.zero_add]
  rw [affine_digit i a ((pow_dvd_pow q hi).trans hd), hz]
  rfl

/-- Applying a permutation of affine form to the window leaves its
continuation value unchanged. -/
theorem value_permuted (k a : ℕ) (hd : q^k ∣ N) (ha : Nat.Coprime a q)
    (b : ZMod N) (φ : Equiv.Perm (ZMod N)) (hφ : ∀ x, φ x = (a : ZMod N)*x+b)
    (p : ZMod N → ℝ) :
    value (digit q) k 0 (fun x => p (φ.symm x)) = value (digit q) k 0 p := by
  rw [← value_reindex φ]
  simp only [Equiv.symm_apply_apply]
  simp_rw [hφ]
  exact value_affine k a hd ha b p

end
end Collatz.Carry
