import Collatz.Rotation

/-!
The local swap 10 → 01 preserves the total count. Its displacement in
the decoded input depends only on the location and the prior odd count,
even when an arbitrary suffix has already been specified.
-/
namespace Collatz

theorem bit_add (w a b : Nat) : bit w (a+b) = bit (w/2^a) b := by
  simp only [bit, Nat.pow_add, Nat.div_div_eq_div_mul]

theorem offset_add (w a b : Nat) :
    offset w (a+b) =
      3^(ones (w/2^a) b)*offset w a + 2^a*offset (w/2^a) b := by
  induction b with
  | zero => simp [ones, offset]
  | succ b ih =>
    rw [Nat.add_succ, offset, ih, bit_add, ones, offset]
    rw [Nat.pow_add, Nat.pow_add]
    simp only [Nat.mul_add]
    ac_rfl

theorem offset_append {r a : Nat} (hr : r < 2^a) (q b : Nat) :
    offset (r+2^a*q) (a+b) = 3^(ones q b)*offset r a + 2^a*offset q b := by
  have h : code (decode r a) a = (r+2^a*q)%2^a := by
    rw [Nat.add_mul_mod_self_left, code_decode]
  have e := (word_data h).2.trans (word_data (code_decode r a)).2.symm
  rw [offset_add, e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hr, Nat.zero_add]

/-- The parameter c is one for the time word 10 and two for 01. -/
def pairWord (u a c v : Nat) := u + 2^a*(c + 2^2*v)

theorem pair_count {u a c : Nat} (hu : u < 2^a) (hc : c = 1 ∨ c = 2) (v t : Nat) :
    ones (pairWord u a c v) (a+(2+t)) = ones u a + 1 + ones v t := by
  have e : ones c 2 = 1 := by rcases hc with rfl|rfl <;> decide
  have h : c < 2^2 := by omega
  rw [pairWord, ones_append hu, ones_append h, e, Nat.add_assoc]

theorem pair_offset {u a c : Nat} (hu : u < 2^a) (hc : c = 1 ∨ c = 2) (v t : Nat) :
    offset (pairWord u a c v) (a+(2+t)) =
      3^(1+ones v t)*offset u a + 2^a*(3^(ones v t)*c + 2^2*offset v t) := by
  have e : ones c 2 = 1 := by rcases hc with rfl|rfl <;> decide
  have f : offset c 2 = c := by rcases hc with rfl|rfl <;> decide
  have h : c < 2^2 := by omega
  rw [pairWord, offset_append hu, ones_append h, e, offset_append h, f]

theorem swap_offset {u a : Nat} (hu : u < 2^a) (v t : Nat) :
    offset (pairWord u a 2 v) (a+(2+t)) =
      offset (pairWord u a 1 v) (a+(2+t)) + 2^a * 3^(ones v t) := by
  rw [pair_offset hu (Or.inr rfl), pair_offset hu (Or.inl rfl)]
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
  omega

/-- Inverse parity displacement. The factor 3^(ones u a + 1) is invertible
    modulo 2^k. There is no suffix dependence in the displacement. -/
theorem swap_residue {u a : Nat} (hu : u < 2^a) (v t : Nat) :
    let k := a+(2+t)
    let f := 3^(ones u a + 1)
    (f * decode (pairWord u a 2 v) k + 2^a) % 2^k =
      f * decode (pairWord u a 1 v) k % 2^k := by
  let k := a+(2+t)
  let x := pairWord u a 1 v
  let y := pairWord u a 2 v
  have ex := (divides_iff_code _ _ _).mpr (code_decode x k)
  have ey := (divides_iff_code _ _ _).mpr (code_decode y k)
  have fx : ones x k = ones u a+1+ones v t := pair_count hu (Or.inl rfl) v t
  have fy : ones y k = ones u a+1+ones v t := pair_count hu (Or.inr rfl) v t
  have off : offset y k = offset x k + 2^a*3^(ones v t) := swap_offset hu v t
  rw [numeratorAt, fx, Nat.pow_add 3 (ones u a+1) (ones v t), Nat.mul_comm _ (3^(ones v t)), Nat.mul_assoc] at ex
  rw [numeratorAt, fy, Nat.pow_add 3 (ones u a+1) (ones v t), Nat.mul_comm _ (3^(ones v t)), Nat.mul_assoc, off] at ey
  apply residue_unique (s := ones v t) (c := offset x k)
  · rw [Nat.mul_add, Nat.mul_comm (3^(ones v t)) (2^a), Nat.add_assoc,
      Nat.add_comm (2^a*3^(ones v t))]
    exact ey
  · exact ex

end Collatz
