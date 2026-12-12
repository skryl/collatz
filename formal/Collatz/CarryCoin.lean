import Collatz.CarryModel

/-!
# Fixed-length fair bit strings

Concatenating independent strings represents a segment of the same
experiment. The law of any observable after a concatenated segment is
computed by two successive averages.
-/

namespace Collatz.Carry

open Finset
noncomputable section

namespace Return

def Bits : ℕ → Type
  | 0 => Unit
  | r+1 => Bool × Bits r

instance instFintypeBits : ∀ r, Fintype (Bits r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 =>
    letI : Fintype (Bits r) := instFintypeBits r
    inferInstanceAs (Fintype (Bool × Bits r))

theorem card_bits (r : ℕ) : Fintype.card (Bits r) = 2^r := by
  induction r with
  | zero => change Fintype.card Unit = 2^0; simp
  | succ r ih =>
    change Fintype.card (Bool × Bits r) = 2^(r+1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

def coin (r : ℕ) : Law (Bits r) where
  p _ := (1/2)^r
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, card_bits, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num

@[simp] theorem coin_zero (f : Bits 0 → ℝ) : (coin 0).expct f = f () := by
  change ∑ x : Unit, (1 / (2:ℝ)) ^ 0 * f x = f ()
  rw [Fintype.sum_unique]; norm_num

theorem coin_succ (r : ℕ) (f : Bits (r+1) → ℝ) :
    (coin (r+1)).expct f =
    ((coin r).expct (fun t => f (false, t)) + (coin r).expct (fun t => f (true, t))) / 2 := by
  change (∑ x : Bool × Bits r, (1 / (2:ℝ)) ^ (r+1) * f x) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Law.expct, coin, add_div, sum_div]
  rw [add_comm]
  congr 1 <;> exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring

/-- Evaluation of a fixed number of steps. -/
def play (g : ℕ → Bool → ℕ) : ∀ r, ℕ → Bits r → ℕ
  | 0, z, _ => z
  | r+1, z, t => play g r (g z t.1) t.2

theorem coin_play (g : ℕ → Bool → ℕ) (j r z : ℕ) (f : ℕ → ℝ) :
    (coin (j+r)).expct (fun t => f (play g (j+r) z t)) =
    (coin j).expct (fun t => (coin r).expct (fun u => f (play g r (play g j z t) u))) := by
  induction j generalizing z with
  | zero => rw [Nat.zero_add, coin_zero]; rfl
  | succ j ih =>
    rw [Nat.succ_add, coin_succ, coin_succ j]
    simp only [play, ih]

end Return

end

end Collatz.Carry
