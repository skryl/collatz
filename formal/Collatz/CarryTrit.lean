import Collatz.CarryGain
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! # Connectivity above a low ternary digit -/

namespace Collatz.Carry

private theorem low_eq {q N : ℕ} [NeZero N] (h : q ∣ N) (x y : ZMod N) :
    ZMod.castHom h (ZMod q) x = ZMod.castHom h (ZMod q) y ↔ q ∣ (x-y).val := by
  rw [← sub_eq_zero, ← map_sub, ZMod.castHom_apply, ← ZMod.natCast_val,
    ZMod.natCast_eq_zero_iff]

private theorem reach {N : ℕ} [NeZero N] {a b : ZMod N}
    (h : Nat.gcd a.val N ∣ b.val) :
    ∃ n : ℕ, n ≤ Fintype.card (ZMod N) ∧ b = n • a := by
  obtain ⟨k,hk⟩ := h
  let u := a⁻¹ * (k : ZMod N)
  refine ⟨u.val, by rw [ZMod.card]; exact (ZMod.val_lt _).le, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  calc
    b = ↑b.val := (ZMod.natCast_zmod_val _).symm
    _ = (a * a⁻¹) * (k : ZMod N) := by
      rw [hk, Nat.cast_mul, ZMod.mul_inv_eq_gcd]
    _ = u * a := by unfold u; ring

/-- Two shifts that differ in their first block of L trits generate
every translation preserving that block. -/
theorem trit_connects {N L m : ℕ} [NeZero N] (hN : N = 3^m)
    (hd : 3^L ∣ N) : Connects (ZMod.castHom hd (ZMod (3^L))) := by
  intro x y hxy u v huv
  have h₁ := mt (low_eq hd x y).mpr hxy
  have h₂ := (low_eq hd u v).mp huv
  have hg : Nat.gcd (x-y).val N ∣ 3^L := by
    have hpow : Nat.gcd (x-y).val N ∣ 3^m :=
      (Nat.gcd_dvd_right _ _).trans (dvd_of_eq hN)
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hpow
    rw [hj]
    apply pow_dvd_pow
    by_contra! hlt
    exact h₁ ((pow_dvd_pow 3 hlt.le).trans (hj ▸ Nat.gcd_dvd_left _ _))
  obtain ⟨n,hn,he⟩ := reach (a := x-y) (b := u-v) (hg.trans h₂)
  exact ⟨n,hn,by rw [← he]; abel⟩

end Collatz.Carry
