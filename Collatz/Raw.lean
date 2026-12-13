import Collatz.Word

/-!
Two finite coordinates of the same parity word. The binary recurrence
constructs the low digits of -3^(-s) and the ternary recurrence constructs
2^(-t) mod 3^s. They share a single integer carry.
-/
namespace Collatz

def ternaryInverse (s : Nat) : Nat → Nat
  | 0 => 1
  | j+1 =>
    let z := ternaryInverse s j
    (z + 3^s * (z%2)) / 2

def inverseDigits (s : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => inverseDigits s j + 2^j * (ternaryInverse s j % 2)

theorem inverse_half (s j : Nat) :
    2 * ternaryInverse s (j+1) =
      ternaryInverse s j + 3^s * (ternaryInverse s j % 2) := by
  simp only [ternaryInverse]
  have e := odd_pow s
  rcases Nat.mod_two_eq_zero_or_one (ternaryInverse s j) with h|h <;>
    rw [h] <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

theorem inverse_pair (s t : Nat) :
    2^t * ternaryInverse s t = 1 + 3^s * inverseDigits s t := by
  induction t with
  | zero => simp [ternaryInverse, inverseDigits]
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, inverse_half, Nat.mul_add, ih, inverseDigits,
      Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm (2^t)]

theorem inverse_ranges (s t : Nat) (hs : 0 < s) :
    ternaryInverse s t < 3^s ∧ inverseDigits s t < 2^t := by
  induction t with
  | zero =>
    have l := Nat.pow_le_pow_right (by decide : 0 < 3) hs
    simp only [ternaryInverse, inverseDigits, Nat.pow_zero]
    omega
  | succ t ih =>
    have c := inverse_half s t
    have x := Nat.mul_le_mul_left (2^t) (show ternaryInverse s t % 2 ≤ 1 by omega)
    have y := Nat.mul_le_mul_left (3^s) (show ternaryInverse s t % 2 ≤ 1 by omega)
    rw [inverseDigits, Nat.two_pow_succ]
    omega

/-- The next d binary digits, after skipping t. -/
def digitWindow (s t d : Nat) := inverseDigits s (t+d) / 2^t

theorem inverse_prefix (s t d : Nat) : inverseDigits s (t+d) % 2^t = inverseDigits s t := by
  have small : inverseDigits s t < 2^t := by
    induction t with
    | zero => simp [inverseDigits]
    | succ j ih =>
      have x := Nat.mul_le_mul_left (2^j) (show ternaryInverse s j % 2 ≤ 1 by omega)
      rw [inverseDigits, Nat.two_pow_succ]
      omega
  induction d with
  | zero => exact Nat.mod_eq_of_lt small
  | succ d ih =>
    rw [← Nat.add_assoc, inverseDigits, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]

theorem inverse_shift (s t d : Nat) :
    2^d * ternaryInverse s (t+d) =
      ternaryInverse s t + 3^s * digitWindow s t d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
  have z := Nat.mod_add_div (inverseDigits s (t+d)) (2^t)
  rw [inverse_prefix] at z
  rw [← Nat.mul_assoc, ← Nat.pow_add, inverse_pair, Nat.mul_add, inverse_pair,
      Nat.mul_left_comm (2^t) (3^s), Nat.add_assoc, ← Nat.mul_add, digitWindow, z]

def rawCarry (w N : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 3^(bit w j) * rawCarry w N j +
           bit w j * ternaryInverse (ones w (j+1)) (N-j)

def rawSource (w N : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => rawSource w N j +
           2^j * bit w j * inverseDigits (ones w (j+1)) (N-j)

def rawDigits (w N d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => rawDigits w N d j +
           bit w j * digitWindow (ones w (j+1)) (N-j) d

theorem carry_pair {w N k : Nat} (hk : k ≤ N) :
    2^N * rawCarry w N k = 3^(ones w k) * rawSource w N k + offset w k := by
  induction k with
  | zero => simp [rawCarry, rawSource, offset]
  | succ j ih =>
    have le : j ≤ N := by omega
    have e := inverse_pair (ones w (j+1)) (N-j)
    have t : 2^N * (bit w j * ternaryInverse (ones w (j+1)) (N-j)) =
        bit w j * 2^j + 3^(ones w (j+1)) *
          (2^j * bit w j * inverseDigits (ones w (j+1)) (N-j)) := by
      conv => lhs; arg 1; rw [← Nat.add_sub_of_le le, Nat.pow_add]
      rw [Nat.mul_assoc, Nat.mul_left_comm (2^(N-j)), e,
        Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm (bit w j) (2^j)]
      ac_rfl
    rw [rawCarry, Nat.mul_add, t, Nat.mul_left_comm (2^N), ih le, rawSource,
        Nat.mul_add (3^(ones w (j+1))), offset, Nat.mul_add (3^(bit w j))]
    have f : 3^(ones w (j+1)) = 3^(ones w j) * 3^(bit w j) := by
      rw [ones, Nat.pow_add]
    rw [f]
    ac_rfl

theorem raw_shift {w N k : Nat} (hk : k ≤ N) (d : Nat) :
    2^d * rawCarry w (N+d) k = rawCarry w N k + 3^(ones w k) * rawDigits w N d k := by
  induction k with
  | zero => simp [rawCarry, rawDigits]
  | succ j ih =>
    have l : j ≤ N := by omega
    have e : N+d-j = N-j+d := by omega
    rw [rawCarry, Nat.mul_add, e, Nat.mul_left_comm (2^d) (3^(bit w j)), ih l,
        Nat.mul_left_comm (2^d) (bit w j), inverse_shift, rawCarry, rawDigits,
        Nat.mul_add (3^(bit w j)), Nat.mul_add (bit w j),
        Nat.mul_add (3^(ones w (j+1)))]
    have f : 3^(ones w (j+1)) = 3^(ones w j) * 3^(bit w j) := by
      rw [ones, Nat.pow_add]
    rw [f]
    ac_rfl

theorem raw_congruence (w N d : Nat) :
    2^d ∣ rawCarry w N N + 3^(ones w N) * rawDigits w N d N :=
  ⟨_, (raw_shift (Nat.le_refl N) d).symm⟩

theorem raw_endpoint (w N : Nat) :
    code (rawSource w N N) N = w%2^N ∧ orbit (rawSource w N N) N = rawCarry w N N :=
  (word_boundary _ _ _ _).mp (carry_pair (Nat.le_refl N)).symm

theorem raw_reduction (w N : Nat) :
    rawSource w N N % 2^N = decode w N ∧
    rawCarry w N N % 3^(ones w N) = orbit (decode w N) N := by
  obtain ⟨h,e⟩ := raw_endpoint w N
  have a := (code_eq_iff _ _ _).mp (h.trans (code_decode w N).symm)
  rw [Nat.mod_eq_of_lt (decode_lt _ _)] at a
  obtain ⟨_,t,z⟩ := split_boundary (rawSource w N N) N
  rw [e, a, ← (word_data h).1] at z
  have l := carry_lt (decode_lt w N)
  rw [a, ← (word_data h).1] at t
  rw [← t] at l
  exact ⟨a, by rw [z, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]⟩

end Collatz
