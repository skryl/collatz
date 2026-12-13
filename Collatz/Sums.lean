import Std

/-!
Signed differences of swap counts. A collision gives a binary carry
sequence starting at zero, with weights that are powers of three.
The spacing and size conditions below force cancellation inside each block.
See notes/Sumset.md for the derivation of those conditions.
-/
namespace Collatz

theorem cancel_ternary {u v : Nat} {z : Int}
    (h : (2:Int)^u ∣ 3^v*z) : (2:Int)^u ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  have c : Nat.Coprime 2 3 := by decide
  exact ((c.pow_left u).pow_right v).dvd_of_dvd_mul_left h

theorem single_cancel {a : Nat} {d : Int} (hd : d.natAbs ≤ 13)
    (h : (2:Int)^5 ∣ 3^a*d) : d = 0 := by
  have z : (32:Int) ∣ d := cancel_ternary h
  omega

theorem pair_cancel {a : Nat} {d e : Int} (hd : d.natAbs ≤ 13) (he : e.natAbs ≤ 13)
    (h : (2:Int)^8 ∣ 3^a*(9*d + 8*e)) : 9*d + 8*e = 0 := by
  have z : (256:Int) ∣ 9*d + 8*e := cancel_ternary h
  omega

theorem triple_cancel {a : Nat} {d e f : Int}
    (hd : d.natAbs ≤ 13) (he : e.natAbs ≤ 13) (hf : f.natAbs ≤ 13)
    (h : (2:Int)^11 ∣ 3^a*(81*d + 72*e + 64*f)) :
    81*d + 72*e + 64*f = 0 := by
  have z : (2048:Int) ∣ 81*d + 72*e + 64*f := cancel_ternary h
  have z₁ : (8:Int) ∣ d := by omega
  have z₂ : (64:Int) ∣ 9*d + 8*e := by omega
  omega

/-- The first local obstruction to extending this rule to fourteen summands. -/
theorem fourteen_carry : (81*8 + 72*7 + 64*14 : Int) = 2^11 := by decide

end Collatz
