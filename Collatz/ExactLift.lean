import Collatz.Raw

/-!
A prescribed last odd step selects one of two consecutive lifts. This
also proves the formula used for the least input with exact gap lengths.
-/
namespace Collatz

def makeOdd (y q : Nat) := if y % 2 = 1 then y else y+q

def exactLift (w k : Nat) :=
  let x := decode w k
  if orbit x k % 2 = 1 then x else x + 2^k

theorem exactLift_spec (w k : Nat) :
    exactLift w k < 2^(k+1) ∧
    code (exactLift w k) k = w%2^k ∧
    orbit (exactLift w k) k % 2 = 1 ∧
    orbit (exactLift w k) k =
      makeOdd (rawCarry w k k % 3^(ones w k)) (3^(ones w k)) := by
  have l := decode_lt w k
  have c := code_decode w k
  have o := (word_data c).1
  have t := odd_pow (ones w k)
  rw [Nat.two_pow_succ, (raw_reduction w k).2, exactLift, makeOdd]
  by_cases p : orbit (decode w k) k % 2 = 1
  · simp only [p, ite_true]
    exact ⟨by omega, c, True.intro, True.intro⟩
  obtain ⟨r,_,s⟩ := lift (decode w k) k 1
  rw [Nat.mul_one, c] at r
  rw [Nat.mul_one, ← o, Nat.mul_one] at s
  simp only [p, ite_false]
  refine ⟨by omega,r,?_,s⟩
  rw [s]
  omega

theorem exactLift_mod {n w k : Nat} (e : code n k = w%2^k)
    (o : orbit n k % 2 = 1) :
    n%2^(k+1) = exactLift w k := by
  obtain ⟨l,c,f,_⟩ := exactLift_spec w k
  have q : code n (k+1) = code (exactLift w k) (k+1) := by
    rw [code, code, c, e, o, f]
  rw [(code_eq_iff _ _ _).mp q, Nat.mod_eq_of_lt l]

theorem exactLift_le {n w k : Nat} (e : code n k = w%2^k)
    (o : orbit n k % 2 = 1) : exactLift w k ≤ n := by
  rw [← exactLift_mod e o]
  exact Nat.mod_le _ _

theorem odd_lift_residues {d q z y : Nat} (hd : 0 < d) (hq : q%2 = 1)
    (hz : z%2 = 1) :
    makeOdd y q % 2^d = z ↔ y % 2^d = z ∨ (y+q) % 2^d = z := by
  have mod2 (a : Nat) (e : a % 2^d = z) : a%2 = 1 := by
    rw [← e] at hz
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rwa [Nat.pow_succ, Nat.mod_mul_left_mod] at hz
  unfold makeOdd
  split
  · exact ⟨Or.inl, fun h => h.resolve_right fun f => by have := mod2 _ f; omega⟩
  · exact ⟨Or.inr, fun h => h.resolve_left fun f => by have := mod2 _ f; omega⟩

theorem carry_to_odd {d w k z : Nat} (hd : 0 < d) (hz : z%2 = 1) :
    orbit (exactLift w k) k % 2^d = z ↔
      let y := rawCarry w k k % 3^(ones w k)
      y % 2^d = z ∨ (y+3^(ones w k)) % 2^d = z := by
  rw [(exactLift_spec w k).2.2.2]
  exact odd_lift_residues hd (odd_pow _) hz

end Collatz
