import Collatz.Sum

/-!
A tilted parity contraction with the terminal height left open. On families
that never merge at equal times, the same estimate can be reapplied to a
smaller terminal interval. The constants below use only integer arithmetic.
-/
namespace Collatz

theorem paired_odds (r k c : Nat) :
    c^(odds r (k+1)) + c^(odds (2^k+r) (k+1)) = (1+c)*c^(odds r k) := by
  have h : 2^k+r = r+2^k*1 := by omega
  rw [h, odds, odds, (lift r k 1).2.1, next_parity]
  rcases Nat.mod_two_eq_zero_or_one (orbit r k) with e|e <;>
    rw [e] <;> simp [Nat.pow_succ, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem moment (k c : Nat) :
    total (fun r => c^(odds r k)) (2^k) = (1+c)^k := by
  induction k with
  | zero => simp [total, odds]
  | succ k ih =>
    rw [Nat.two_pow_succ, total_split, ← total_add]
    simp only [paired_odds]
    rw [total_mul, ih, Nat.pow_succ, Nat.mul_comm]

def forward (x : Nat → Nat) (k i : Nat) := orbit (x i) k

/-- A family of starts with no equal-time collisions, at any future time. -/
def Parallel (x : Nat → Nat) (N : Nat) : Prop :=
  ∀ j, DistinctOn (forward x j) N

theorem parallel_shift {x : Nat → Nat} {N : Nat} (h : Parallel x N) (k : Nat) :
    Parallel (forward x k) N := by
  intro j
  simpa only [DistinctOn, forward, orbit, run_add] using h (k+j)

/-- Charge a start either to its tilted input weight or to its small output.
    This inequality alone does not require injectivity at the output. -/
theorem hit_transfer {x : Nat → Nat} {N : Nat} (h : DistinctOn x N)
    (k s c : Nat) (hc : 0 < c) :
    c^(s+1)*hits x N (2^k) ≤
      (1+c)^k + c^(s+1)*hits (forward x k) N (3^s) := by
  have m := injection_test h (fun i => c^(odds i k)) (2^k)
  rw [moment] at m
  apply Nat.le_trans _ (Nat.add_le_add m (Nat.le_refl _))
  unfold hits
  rw [← total_mul, ← total_mul, ← total_add]
  apply total_le
  intro i _
  by_cases lo : x i < 2^k
  · rw [ite_eq_left lo, Nat.mul_one, ite_eq_left lo]
    by_cases lt : odds (x i) k ≤ s
    · have b : forward x k i < 3^s :=
        Nat.lt_of_lt_of_le (carry_lt lo) (Nat.pow_le_pow_right (by decide) lt)
      rw [ite_eq_left b, Nat.mul_one]
      omega
    · exact Nat.le_trans (Nat.pow_le_pow_right hc (by omega : s+1 ≤ odds (x i) k))
        (Nat.le_add_right _ _)
  · simp [lo]

theorem hits_mono {a b : Nat} (h : a ≤ b) (x : Nat → Nat) (N : Nat) :
    hits x N a ≤ hits x N b := by
  apply total_le
  intro i _
  split <;> split <;> omega

/-- A single block of eight parity wires. -/
theorem hit_block {x : Nat → Nat} {N : Nat} (h : Parallel x N) (t : Nat) :
    hits x N (256^(t+1)) ≤ 16*206^(t+1) +
      hits (forward x (8*(t+1))) N (256^t) := by
  let k := 8*(t+1)
  let s := 5*t
  have a : 2^k = 256^(t+1) := by rw [Nat.pow_mul]
  have b : 3^s ≤ 256^t := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have c : 3^k ≤ 2^(s+1)*(16*206^(t+1)) := by
    have e := Nat.pow_le_pow_left (by decide : 3^8 ≤ 2^5*206) (t+1)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at e
    have g : 2^(5*(t+1)) = 2^(s+1)*16 := by
      rw [show 5*(t+1) = (s+1)+4 by unfold s; omega, Nat.pow_add]
    rw [g, Nat.mul_assoc] at e
    exact e
  have d := hit_transfer (x := x) (N := N) (h 0) k s 2 (by decide)
  rw [a] at d
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (s+1))
  rw [Nat.mul_add]
  exact Nat.le_trans d (Nat.add_le_add c (Nat.mul_le_mul_left _ (hits_mono b _ _)))

/-- Uniform sparsity in every family with no equal-time collisions. -/
theorem parallel_sparse {x : Nat → Nat} {N : Nat} (h : Parallel x N) (t : Nat) :
    hits x N (256^t) ≤ 17*206^t := by
  induction t generalizing x with
  | zero =>
    have a := hits_le (x := x) (N := N) (h 0) 1
    simp
    omega
  | succ t ih =>
    have a := hit_block h t
    have b := ih (parallel_shift h (8*(t+1)))
    rw [Nat.pow_succ 206] at a ⊢
    omega

end Collatz
