import Collatz.Fragment

/-!
An edit of the early parity word. Keep the suffix fixed, and give the
prefix three possible positions two bits apart. In the ternary coordinate
of the decoded phase this sets one trit freely and preserves every lower
trit. All moduli, word lengths and offsets in this file are unbounded.
-/
namespace Collatz

/-- A natural number representing the inverse of 2^N modulo 3^L. -/
def invBinary (N L : Nat) := ((3^L + 1) / 2)^N

theorem invBinary_spec (N L : Nat) :
    2^N * invBinary N L % 3^L = 1 % 3^L := by
  have m := Nat.mod_add_div (3^L) 2
  rw [odd_pow] at m
  have e : 2 * ((3^L+1)/2) = 3^L + 1 := by omega
  unfold invBinary
  rw [← Nat.mul_pow, e, Nat.pow_mod, Nat.mod_eq_sub_mod (by omega : 3^L ≤ 3^L+1),
    Nat.add_sub_cancel_left, ← Nat.pow_mod, Nat.one_pow]

theorem invBinary_unit (N : Nat) {L : Nat} (h : 0 < L) :
    invBinary N L % 3 ≠ 0 := by
  have e := congrArg (fun x => x % 3) (invBinary_spec N L)
  have d : 3 ∣ 3^L := Nat.pow_one 3 ▸ Nat.pow_dvd_pow 3 h
  simp only [Nat.mod_mod_of_dvd _ d] at e
  intro f
  rw [Nat.mul_mod, f, Nat.mul_zero] at e
  contradiction

theorem offset_unit (w k : Nat) (h : 0 < ones w k) : offset w k % 3 ≠ 0 := by
  induction k with
  | zero => simp [ones] at h
  | succ k ih =>
    rw [ones] at h
    rw [offset]
    rcases (show bit w k = 0 ∨ bit w k = 1 from Nat.mod_two_eq_zero_or_one _) with b|b
    · simp only [b, Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_mul] at h ⊢
      exact ih h
    · rw [b, Nat.pow_one, Nat.one_mul, Nat.mul_add_mod]
      intro e
      have c := (by decide : Nat.Coprime 3 2).pow_right k
      have bad := c.dvd_of_dvd_mul_left (n := 1) (by
        rw [Nat.mul_one]
        exact Nat.dvd_of_mod_eq_zero e)
      contradiction

theorem trit_unit_mul {a b : Nat} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    a*b % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with x|x <;>
    rcases (show b%3 = 1 ∨ b%3 = 2 by omega) with y|y <;> rw [x,y] <;> decide

/-- The four zeros outside u may sit before it, after it, or two each way.
    The chronological order of the word is from low to high bits. -/
def slot (u a v e : Nat) := 2^(2*e)*u + 2^(a+4)*v

theorem slot_data {u a e : Nat} (hu : u < 2^a) (he : e ≤ 2) (v b : Nat) :
    ones (slot u a v e) (a+4+b) = ones u a + ones v b ∧
    offset (slot u a v e) (a+4+b) =
      3^(ones v b)*(4^e*offset u a) + 2^(a+4)*offset v b := by
  have lt : 2^(2*e)*u < 2^(2*e+a) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos _)
  have h := Nat.lt_of_lt_of_le lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*e+a ≤ a+4 by omega))
  rw [slot, ones_append h, offset_append h]
  have aux : ∀ w r i, w < 2^r →
      ones w (r+i) = ones w r ∧ offset w (r+i) = offset w r := by
    intro w r i g
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have j := Nat.lt_of_lt_of_le g
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right r i))
      have f : bit w (r+i) = 0 := by simp [bit, Nat.div_eq_of_lt j]
      rw [Nat.add_succ, ones, offset, f, ih.1, ih.2]
      simp
  have z := aux 0 0 (2*e) (by decide)
  simp only [Nat.zero_add, ones, offset] at z
  have pad := aux _ _ (4-2*e) lt
  rw [show 2*e+a+(4-2*e) = a+4 by omega] at pad
  rw [pad.1, pad.2, ← Nat.zero_add (2^(2*e)*u),
    ones_append (Nat.two_pow_pos _), offset_append (Nat.two_pow_pos _), z.1, z.2]
  simp [Nat.pow_mul]

/-- This is the elementary carry rule 4^e = 1 + 3e modulo 9, for e = 0,1,2. -/
theorem slot_trit (x f g e : Nat) (he : e ≤ 2) :
    (x+3^g*(4^e*f)) % 3^(g+1) = (x+3^g*f) % 3^(g+1) ∧
    (x+3^g*(4^e*f)) / 3^(g+1) % 3 = ((x/3^g+f)/3 + e*f) % 3 := by
  have p : 0 < 3^g := Nat.pow_pos (by decide)
  constructor
  · have hu : (4^e*f)%3 = f%3 := by
      rw [Nat.mul_mod, Nat.pow_mod]
      simp
    rw [Nat.pow_succ, Nat.add_mod, Nat.mul_mod_mul_left, hu,
      ← Nat.mul_mod_mul_left, ← Nat.add_mod]
  · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ p]
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl|rfl|rfl <;>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] <;> omega

theorem trit_choice (q f t : Nat) (hf : f%3 ≠ 0) :
    ∃ e ≤ 2, (q+e*f)%3 = t%3 := by
  have all : ∀ a b c : Fin 3, b.val ≠ 0 → ∃ d : Fin 3,
      (a.val+d.val*b.val)%3 = c.val := by decide
  obtain ⟨e,he⟩ := all ⟨q%3, Nat.mod_lt _ (by decide)⟩ ⟨f%3, Nat.mod_lt _ (by decide)⟩
    ⟨t%3, Nat.mod_lt _ (by decide)⟩ hf
  refine ⟨e.val, Nat.le_of_lt_succ e.isLt, ?_⟩
  change (q%3 + e.val*(f%3))%3 = t%3 at he
  rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_mod, ← Nat.add_mod] at he
  exact he

/-- Ternary residue of the offset on a time-N phase denominator. -/
def tritCoordinate (w k N : Nat) := invBinary N (ones w k) * offset w k

theorem tritCoordinate_spec (w k N : Nat) :
    (2^N * tritCoordinate w k N) % 3^(ones w k) = offset w k % 3^(ones w k) := by
  rw [tritCoordinate, ← Nat.mul_assoc, Nat.mul_mod, invBinary_spec,
    ← Nat.mul_mod, Nat.one_mul]

/-- Choose any value for trit g+1. The lower g+1 trits, including the
    spare low trit, agree with those before the edit (slot 2). -/
theorem steer_one_trit {u a : Nat} (hu : u < 2^a) (hp : 0 < ones u a)
    (v b N target : Nat) :
    let g := ones v b
    let value := fun e => tritCoordinate (slot u a v e) (a+4+b) N
    ∃ e ≤ 2, value e % 3^(g+1) = value 2 % 3^(g+1) ∧
      value e / 3^(g+1) % 3 = target%3 := by
  let g := ones v b
  let c := invBinary N (ones u a + g)
  let x := c * 2^(a+4) * offset v b
  let f := c * offset u a
  have form : ∀ e ≤ 2, tritCoordinate (slot u a v e) (a+4+b) N =
      x + 3^g*(4^e*f) := by
    intro e he
    obtain ⟨h1,h2⟩ := slot_data hu he v b
    rw [tritCoordinate, h1, h2, Nat.mul_add, Nat.add_comm]
    unfold f x c g
    ac_rfl
  have unit : f%3 ≠ 0 := trit_unit_mul
    (invBinary_unit _ (show 0 < ones u a + g by omega)) (offset_unit _ _ hp)
  obtain ⟨e,he,hit⟩ := trit_choice ((x/3^g+f)/3) f target unit
  refine ⟨e,he,?_⟩
  dsimp only
  rw [form e he, form 2 (by decide)]
  exact ⟨(slot_trit x f g e he).1.trans (slot_trit x f g 2 (by decide)).1.symm,
    (slot_trit x f g e he).2.trans hit⟩

/-- Reduction modulo 3^L keeps the requested trit exactly when it lies
    within the available L trits. -/
theorem trit_reduce {g L : Nat} (h : g+2 ≤ L) (x : Nat) :
    x % 3^L / 3^(g+1) % 3 = x / 3^(g+1) % 3 := by
  have d : 3 * 3^(g+1) ∣ 3^L := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_dvd_pow 3 h
  rw [← Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd x d,
    Nat.mod_mul_left_div_self]

/-- For an actual reduced coordinate the prefix must have at least two
    ones. The sweep stops after the edit through the second one. -/
theorem steer_residue {u a : Nat} (hu : u < 2^a) (hp : 2 ≤ ones u a)
    (v b N target : Nat) :
    let g := ones v b
    let L := ones u a + g
    let value := fun e => tritCoordinate (slot u a v e) (a+4+b) N % 3^L
    ∃ e ≤ 2, value e % 3^(g+1) = value 2 % 3^(g+1) ∧
      value e / 3^(g+1) % 3 = target%3 := by
  obtain ⟨e,he,lo,eq⟩ := steer_one_trit hu (by omega) v b N target
  refine ⟨e,he,?_⟩
  have h : ones v b+2 ≤ ones u a + ones v b := by omega
  have d := Nat.pow_dvd_pow 3
    (show ones v b+1 ≤ ones u a + ones v b by omega)
  simp only [Nat.mod_mod_of_dvd _ d, trit_reduce h]
  exact ⟨lo,eq⟩

end Collatz
