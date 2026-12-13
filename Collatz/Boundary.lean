import Collatz.Orbit

/-!
At a cut after k steps the low k binary digits specify a parity word.
The remaining input is multiplied by 3^s, where s counts the ones.
The other label on the cut is the carry, a number in [0,3^s).
Parity words use the first observation as the least significant bit.
-/
namespace Collatz

def odds (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => odds n k + orbit n k % 2

def code (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => code n k + 2^k * (orbit n k % 2)

theorem odds_le (n k : Nat) : odds n k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [odds]; omega

theorem code_lt (n k : Nat) : code n k < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code, Nat.two_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (orbit n k) with h|h <;> rw [h] <;>
      simp only [Nat.mul_zero, Nat.mul_one] <;> omega

theorem odd_pow (k : Nat) : 3^k % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

theorem step_lift (n q : Nat) :
    step (n + 2*q) = step n + 3^(n%2) * q := by
  unfold step
  rw [Nat.add_mul_mod_self_left]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h] <;> omega

/-- The exact three-wire boundary rule. No constraint on the high part q. -/
theorem lift (n k q : Nat) :
    code (n + 2^k*q) k = code n k ∧
    odds (n + 2^k*q) k = odds n k ∧
    orbit (n + 2^k*q) k = orbit n k + 3^(odds n k)*q := by
  induction k generalizing q with
  | zero => simp [code, odds, orbit, run]
  | succ k ih =>
    obtain ⟨cw, sw, ow⟩ := ih (2*q)
    rw [Nat.pow_succ, Nat.mul_assoc]
    have h : orbit (n + 2^k*(2*q)) k % 2 = orbit n k % 2 := by
      rw [ow, Nat.mul_left_comm (3^_) 2, Nat.add_mul_mod_self_left]
    refine ⟨by simp only [code, cw, h], by simp only [odds, sw, h], ?_⟩
    change step (orbit _ k) = step (orbit n k) + _
    rw [ow, Nat.mul_left_comm (3^_) 2, step_lift, odds, Nat.pow_add,
      Nat.mul_assoc, Nat.mul_left_comm (3^(orbit n k % 2))]

theorem split_boundary (n k : Nat) :
    code n k = code (n % 2^k) k ∧
    odds n k = odds (n % 2^k) k ∧
    orbit n k = orbit (n % 2^k) k + 3^(odds n k)*(n / 2^k) := by
  obtain ⟨cw, sw, ow⟩ := lift (n % 2^k) k (n / 2^k)
  rw [Nat.mod_add_div] at cw sw ow
  exact ⟨cw, sw, sw.symm ▸ ow⟩

theorem carry_lt {n k : Nat} (h : n < 2^k) : orbit n k < 3^(odds n k) := by
  induction k generalizing n with
  | zero => simpa [orbit, run, odds] using h
  | succ k ih =>
    have a := ih (Nat.mod_lt n (Nat.two_pow_pos k))
    obtain ⟨_, sw, ow⟩ := split_boundary n k
    rw [← sw] at a
    have b : n / 2^k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
      (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact h)
    have c : orbit n k < 2*3^(odds n k) := by
      have d := Nat.mul_le_mul_left (3^(odds n k)) (show n/2^k ≤ 1 by omega)
      omega
    change step (orbit n k) < _
    rw [odds, Nat.pow_add]
    unfold step
    rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e <;> simp [e] <;> omega

/-- The bit on the new input wire is uniquely determined by the requested
    parity and the incoming carry. -/
theorem next_parity (n k d : Nat) :
    orbit (n + 2^k*d) k % 2 = (orbit n k % 2 + d % 2) % 2 := by
  rw [(lift n k d).2.2, Nat.add_mod, Nat.mul_mod, odd_pow, Nat.one_mul, Nat.mod_mod]

/-- Encoding a new high bit is a two-point permutation. -/
theorem extend_code (a k d : Nat) :
    code (a+2^k*d) (k+1) =
      code a k + 2^k*((orbit a k % 2 + d % 2) % 2) := by
  rw [code, (lift a k d).1, next_parity]

/-- Invert the bit permutation, low bits first. -/
def decode (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let a := decode w k
    a + 2^k * ((orbit a k + w/2^k) % 2)

theorem decode_lt (w k : Nat) : decode w k < 2^k := by
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    rw [decode, Nat.two_pow_succ]
    have h := Nat.mul_le_mul_left (2^k)
      (show (orbit (decode w k) k + w/2^k) % 2 ≤ 1 by omega)
    omega

theorem code_decode (w k : Nat) : code (decode w k) k = w % 2^k := by
  induction k with
  | zero => simp [code, Nat.mod_one]
  | succ k ih =>
    rw [decode, extend_code, ih, Nat.mod_pow_succ]
    have bit (x y : Nat) : (x%2 + (x+y)%2%2)%2 = y%2 := by omega
    rw [bit]

theorem code_mod (n k : Nat) : code n (k+1) % 2^k = code n k := by
  rw [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (code_lt _ _)]

theorem decode_mod (w k : Nat) : decode (w%2^k) k = decode w k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have h : decode (w%2^(k+1)) k = decode w k := by
      rw [← ih (w % 2^(k+1)), Nat.pow_succ, Nat.mod_mul_right_mod, ih]
    simp only [decode, h]
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.add_mod_mod]

theorem decode_code (n k : Nat) : decode (code n k) k = n % 2^k := by
  induction k with
  | zero => simp [decode, Nat.mod_one]
  | succ k ih =>
    have h : decode (code n (k+1)) k = n % 2^k := by
      rw [← decode_mod, code_mod, ih]
    have high : code n (k+1) / 2^k = orbit n k % 2 := by
      rw [code, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (code_lt _ _), Nat.zero_add]
    have e := next_parity (n%2^k) k (n/2^k)
    rw [Nat.mod_add_div] at e
    simp only [decode, h, high]
    rw [e, Nat.mod_pow_succ]
    have bit (x y : Nat) : (x + (x%2 + y%2)%2)%2 = y%2 := by omega
    rw [bit]

theorem code_eq_iff (a b k : Nat) : code a k = code b k ↔ a % 2^k = b % 2^k := by
  constructor
  · intro h
    rw [← decode_code a, ← decode_code b, h]
  · intro h
    rw [(split_boundary a k).1, (split_boundary b k).1, h]

end Collatz
