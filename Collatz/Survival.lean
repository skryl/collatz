import Collatz.Cells

/-!
Open the time boundary and keep one copy of the input on a comparison wire.
Weights are natural numbers, so that a vanishing contraction really rules out
every path. The time horizon is always finite.
-/
namespace Collatz

/-- All observed heights through the cut, including the cut itself. -/
def Alive (n k : Nat) : Prop := ∀ t ≤ k, n ≤ orbit n t

/-- Product of local comparison tensors after contracting the arithmetic. -/
def weight (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => weight n k * (if n ≤ output n (k+1) then 1 else 0)

theorem weight_one (n k : Nat) : weight n k = 1 ↔ Alive n k := by
  induction k with
  | zero => simp [weight, Alive, orbit, run]
  | succ k ih =>
    have e : Alive n (k+1) ↔ Alive n k ∧ n ≤ orbit n (k+1) := by
      constructor
      · exact fun h => ⟨fun t ht => h t (by omega), h _ (Nat.le_refl _)⟩
      · intro h t ht
        rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · exact h.2
        · exact h.1 _ (by omega)
    rw [e, weight, output_exact]
    split <;> simp_all

theorem weight_binary (n k : Nat) : weight n k = 0 ∨ weight n k = 1 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih => rw [weight]; split <;> simp_all

theorem weight_zero (n k : Nat) :
    weight n k = 0 ↔ ∃ j ≤ k, orbit n j < n := by
  have := weight_binary n k
  rw [show weight n k = 0 ↔ weight n k ≠ 1 by omega, ne_eq, weight_one, Alive]
  simp

/-- The input and output indices are both open. -/
def channel (k n m : Nat) := weight n k * (if output n k = m then 1 else 0)

theorem channel_one (k n m : Nat) :
    channel k n m = 1 ↔ Alive n k ∧ orbit n k = m := by
  unfold channel
  rw [output_exact]
  split <;> simp_all [weight_one]

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_zero (f : Nat → Nat) (b : Nat) :
    total f b = 0 ↔ ∀ i < b, f i = 0 := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [total, Nat.add_eq_zero_iff, ih]
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact h.2
      · exact h.1 _ hlt
    · exact fun h => ⟨fun i hi => h i (by omega), h b (by omega)⟩

/-- Close both boundaries. Start n has exactly L bits, with L ≥ 2. -/
def Z (L k : Nat) :=
  total (fun i => weight (2^(L-1)+i) k) (2^(L-1))

theorem Z_zero (L k : Nat) (hL : 2 ≤ L) :
    Z L k = 0 ↔ ∀ n, 2^(L-1) ≤ n → n < 2^L → ∃ j ≤ k, orbit n j < n := by
  have d : 2^L = 2^(L-1) + 2^(L-1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ L by omega)] using Nat.two_pow_succ (L-1)
  simp only [Z, total_zero, weight_zero]
  constructor
  · intro h n lo hi
    have g := h (n-2^(L-1)) (by omega)
    rwa [Nat.add_sub_of_le lo] at g
  · exact fun h i hi => h _ (by omega) (by omega)

theorem uniform_descent (h : Conjecture) (b : Nat) :
    ∃ k, ∀ n, 1 < n → n < b → ∃ t ≤ k, orbit n t < n := by
  rw [conjecture_iff_descent] at h
  induction b with
  | zero => exact ⟨0, fun n lo hi => by omega⟩
  | succ b ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hb : 1 < b
    · obtain ⟨u, hu⟩ := h b hb
      refine ⟨max u k, ?_⟩
      intro n hn hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact ⟨u, by omega, hu⟩
      obtain ⟨t, ht, he⟩ := hk n hn hlt
      exact ⟨t, by omega, he⟩
    · exact ⟨0, fun n lo hi => by omega⟩

theorem bit_length {n : Nat} (hn : 1 < n) : ∃ L, 2 ≤ L ∧ 2^(L-1) ≤ n ∧ n < 2^L := by
  suffices ∀ b, n < 2^b → ∃ L, 2 ≤ L ∧ 2^(L-1) ≤ n ∧ n < 2^L from
    this n Nat.lt_two_pow_self
  intro b
  induction b with
  | zero => simp; omega
  | succ b ih =>
    intro h
    by_cases lo : n < 2^b
    · exact ih lo
    have : b ≠ 0 := by intro e; subst b; simp at h; omega
    exact ⟨b+1, by omega, Nat.le_of_not_lt lo, h⟩

theorem conjecture_iff_Z :
    Conjecture ↔ ∀ L, 2 ≤ L → ∃ k, Z L k = 0 := by
  constructor
  · intro h L hl
    obtain ⟨k, hk⟩ := uniform_descent h (2^L)
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L-1 by omega)
    exact ⟨k, (Z_zero L k hl).mpr fun n lo hi => hk n (by omega) hi⟩
  · rw [conjecture_iff_descent]
    intro h n hn
    obtain ⟨L, hl, lo, hi⟩ := bit_length hn
    obtain ⟨k, hk⟩ := h L hl
    obtain ⟨j, _, hj⟩ := (Z_zero L k hl).mp hk n lo hi
    exact ⟨j, hj⟩

end Collatz
