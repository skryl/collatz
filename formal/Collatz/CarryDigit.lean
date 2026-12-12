import Collatz.CarryTrit
import Collatz.CarryValue

/-! # Digit translations and the conditional convolution estimate -/

namespace Collatz.Carry
noncomputable section

variable {N q : ℕ} [NeZero N] [NeZero q]

def digit (q : ℕ) (i : ℕ) (x : ZMod N) : ZMod q :=
  ↑(x.val / q^i)

omit [NeZero q] in
theorem digit_zero (hd : q ∣ N) :
    digit q 0 = ⇑(ZMod.castHom hd (ZMod q)) := by
  ext x
  simp only [digit, pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.natCast_val]

omit [NeZero q] [NeZero N] in
theorem digit_nat (i a : ℕ) (hd : q^(i+1) ∣ N) :
    digit q i (a : ZMod N) = ↑(a/q^i) := by
  unfold digit
  rw [ZMod.val_natCast, ← ZMod.natCast_mod, ← Nat.mod_mul_right_div_self,
    ← pow_succ, Nat.mod_mod_of_dvd _ hd, pow_succ, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod]

theorem digit_move (x : ZMod N) (i t : ℕ) (hd : q^(i+1) ∣ N) :
    digit q i (x + (↑(t*q^i):ZMod N)) = digit q i x + ↑t := by
  have h : x + ↑(t*q^i) = ↑(x.val + t*q^i) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [h, digit_nat i _ hd, Nat.add_mul_div_right _ _ (Nat.pow_pos (NeZero.pos _)),
    Nat.cast_add]
  rfl

theorem digit_fix (x : ZMod N) (i t j : ℕ) (hd : q^(i+1) ∣ N) (hj : j < i) :
    digit q j (x + (↑(t*q^i):ZMod N)) = digit q j x := by
  obtain ⟨s,hs⟩ := pow_dvd_pow q (show j+1 ≤ i by omega)
  have hd' := (pow_dvd_pow q (show j+1 ≤ i+1 by omega)).trans hd
  rw [hs, pow_succ, show t*(q^j*q*s) = (t*s*q)*q^j by ring,
    digit_move x j _ hd', Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

theorem digit_transitive {i : ℕ} (hd : q^(i+1) ∣ N) (a b : ZMod q) :
    ∃ φ : Equiv.Perm (ZMod N), ∀ x, (∀ j < i, digit q j (φ x) = digit q j x) ∧
                    (digit q i (φ x) = b ↔ digit q i x = a) := by
  refine ⟨Equiv.addRight (↑((b-a).val*q^i)), fun x =>
    ⟨fun j hj => digit_fix x _ _ _ hd hj, ?_⟩⟩
  change digit q i (x + (↑((b-a).val*q^i):ZMod N)) = b ↔ _
  rw [digit_move _ _ _ hd, ZMod.natCast_zmod_val, ← eq_sub_iff_add_eq,
    show b-(b-a)=a by abel]

/-- Conditional convolution bound for finite ternary windows, including
the normalized continuation score of the remaining digits. -/
theorem digit_gain {L m k : ℕ} (hN : N = 3^m) (hq : q = 3^L) (hd : q^(k+1) ∣ N)
    (p s : ZMod N → ℝ) (h : ∀ x, 0 ≤ s x) (hs : ∑ x, s x = 1)
    (η : ℝ) (hη : 0 < η) :
    uncertainty (digit q 0) s * later (digit q) k 0 p ≤
      η + 2 * (N:ℝ)^4 / η * (sqMass p - sqMass (conv p s)) := by
  have hdiv : q ∣ N := (dvd_pow_self q (Nat.succ_ne_zero k)).trans hd
  have hc : Connects (digit (N := N) q 0) := by
    rw [digit_zero hdiv]
    subst q
    exact trit_connects hN hdiv
  let rep (x : ZMod N) : ZMod N := ↑(digit q 0 x).val
  have hr (x : ZMod N) : digit q 0 x = digit q 0 (rep x) := by
    unfold rep
    rw [digit_zero hdiv, map_natCast, ZMod.natCast_zmod_val]
  have hb : 0 ≤ later (digit q) k 0 p :=
    Finset.sum_nonneg fun _ _ => (value_bound _ _ _ _).1
  have hosc : later (digit q) k 0 p ≤ ∑ x, |p x - p (rep x)| := by
    apply later_osc
    · intro x y he
      unfold rep
      rw [he]
    · intro i _ hi a b
      exact digit_transitive ((pow_dvd_pow q (by omega : i+1 ≤ k+1)).trans hd) a b
  simpa only [ZMod.card] using small_osc p s hc h hs rep hr hb hosc η hη

end
end Collatz.Carry
