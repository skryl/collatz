import Collatz.Split

/-!
Work on the parity side of the reversible network. A word w is packed with
its first bit at the low end. Computing the count and affine offset of the
word requires no start, endpoint, or orbit. One divisibility test enforces
all its parity constraints at once.
-/
namespace Collatz

def bit (w i : Nat) := w / 2^i % 2

def ones (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ones w k + bit w k

def offset (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 3^(bit w k) * offset w k + bit w k * 2^k

def numeratorAt (w k n : Nat) := 3^(ones w k)*n + offset w k

def SafeWord (w k : Nat) : Prop := ∀ j ≤ k, 2^j ≤ 3^(ones w j)

theorem code_prefix {n w k : Nat} (h : code n k = w%2^k) {j : Nat} (hj : j ≤ k) :
    code n j = w%2^j := by
  induction k with
  | zero => rwa [show j = 0 by omega]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · exact h
    · apply ih _ (by omega)
      rw [← code_mod, h, Nat.pow_succ, Nat.mod_mul_right_mod]

theorem word_data {n w k : Nat} (h : code n k = w%2^k) :
    ones w k = odds n k ∧ offset w k = bias n k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have prev := code_prefix h (Nat.le_succ k)
    obtain ⟨s,b⟩ := ih prev
    have p : bit w k = orbit n k % 2 := by
      rw [code, prev, Nat.mod_pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) (Nat.add_left_cancel h.symm)
    rw [ones, offset, odds, bias, p, s, b]
    rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e <;> simp [e]

theorem safe_word_iff {n w k : Nat} (h : code n k = w%2^k) :
    SafeWord w k ↔ Safe n k := by
  constructor
  · intro hw j hj
    rw [← (word_data (code_prefix h hj)).1]
    exact hw _ hj
  · intro hn j hj
    rw [(word_data (code_prefix h hj)).1]
    exact hn _ hj

theorem word_value {n w k : Nat} (h : code n k = w%2^k) :
    numeratorAt w k n = 2^k * orbit n k := by
  rw [numeratorAt, (word_data h).1, (word_data h).2, affine]

theorem residue_unique {a b s c k : Nat}
    (ha : 2^k ∣ 3^s*a+c) (hb : 2^k ∣ 3^s*b+c) :
    a % 2^k = b % 2^k := by
  have aux {x y : Nat} (hx : 2^k ∣ 3^s*x+c) (hy : 2^k ∣ 3^s*y+c) (le : x ≤ y) :
      x%2^k = y%2^k := by
    have d : 2^k ∣ 3^s*(y-x) := by
      rw [Nat.mul_sub, show 3^s*y - 3^s*x = (3^s*y+c)-(3^s*x+c) by omega]
      exact Nat.dvd_sub hy hx
    have cp : Nat.Coprime (2^k) (3^s) :=
      ((by decide : Nat.Coprime 2 3).pow_left k).pow_right s
    obtain ⟨u,hu⟩ := cp.dvd_of_dvd_mul_left d
    rw [← Nat.add_sub_of_le le, hu, Nat.add_mul_mod_self_left]
  rcases Nat.le_total a b with le|le
  · exact aux ha hb le
  · exact (aux hb ha le).symm

theorem divides_iff_code (n w k : Nat) :
    2^k ∣ numeratorAt w k n ↔ code n k = w % 2^k := by
  constructor
  · intro h
    have v : 2^k ∣ numeratorAt w k (decode w k) :=
      ⟨_, word_value (code_decode w k)⟩
    have r := residue_unique (a := n) (b := decode w k) (s := ones w k)
      (c := offset w k) h v
    exact ((code_eq_iff _ _ _).mpr r).trans (code_decode _ _)
  · exact fun e => ⟨_, word_value e⟩

/-- A fixed pair of boundary heights leaves a unique possible word. -/
theorem word_boundary (n w k y : Nat) :
    numeratorAt w k n = 2^k*y ↔ code n k = w%2^k ∧ orbit n k = y := by
  constructor
  · intro h
    have e := (divides_iff_code n w k).mp ⟨_,h⟩
    exact ⟨e, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) ((word_value e).symm.trans h)⟩
  · rintro ⟨e,rfl⟩
    exact word_value e

end Collatz
