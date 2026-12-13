import Collatz.Basic

/-! Think of P b n as saying that n has no predecessor in a given
target set within b steps. The proofs require only the two laws below. -/
namespace Collatz

structure Barrier (P : Nat → Nat → Prop) : Prop where
  weaken : ∀ {a b n}, a ≤ b → P b n → P a n
  prev : ∀ b n, 0 < n → P (b+1) (step n) → P b n

variable {P : Nat → Nat → Prop}

theorem Barrier.double (h : Barrier P) {b n : Nat} (hn : 0 < n) (hb : P (b+1) n) :
    P b (2*n) := by
  apply h.prev _ _ (by omega)
  simpa [step] using hb

theorem Barrier.odd (h : Barrier P) {b n : Nat} (hn : n%2=1) (hb : P (b+1) (3*n+1)) :
    P b n := by
  apply h.prev _ _ (by omega)
  simpa [step, hn] using hb

theorem Barrier.scale (h : Barrier P) {b n : Nat} (d : Nat) (hn : 0 < n)
    (hb : P (b+d) n) : P b (2^d*n) := by
  induction d generalizing b with
  | zero => simpa using hb
  | succ d ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact h.double (Nat.mul_pos (Nat.pow_pos (by decide)) hn) (ih (b := b+1) (by
      rwa [show b+1+d=b+(d+1) by omega]))

end Collatz
