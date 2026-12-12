import Collatz.CarryEndpoint

/-!
# Infinite integer inverse paths

The edge with index n leaves x n. The total at n includes exactly
the first n labels, so the initial cost is zero. Every vertex is a unit
modulo three, including the initial vertex.
-/

namespace Collatz.Carry

structure Path where
  x : ℕ → ℕ
  e : ℕ → ℕ
  total : ℕ → ℕ
  unit : ∀ n, x n % 3 ≠ 0
  pos : ∀ n, 0 < e n
  step : ∀ n, 2^(e n) * x n = 3*x (n+1)+1
  zero : total 0 = 0
  succ : ∀ n, total (n+1) = total n + e n

theorem Path.x_pos (p : Path) (n : ℕ) : 0 < p.x n := by
  have := p.unit n
  omega

theorem Path.total_strict (p : Path) : StrictMono p.total :=
  strictMono_nat_of_lt_succ fun n => by rw [p.succ]; exact Nat.lt_add_of_pos_right (p.pos n)

end Collatz.Carry
