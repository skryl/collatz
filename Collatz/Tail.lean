import Collatz.Moment

/-!
Uniform reciprocal tail control. If the nonnegative weights obey w_i x_i ≤ U,
the sum over x_i ≥ 256^t has size at most 18000 U (206/256)^t. The estimates
are cross-multiplied so only natural numbers occur in the proof.
-/
namespace Collatz

def upperMass (x w : Nat → Nat) (N t : Nat) :=
  total (fun i => if 256^t ≤ x i then w i else 0) N

theorem mass_shell {x w : Nat → Nat} {N U : Nat} (h : Parallel x N)
    (hw : ∀ i < N, w i*x i ≤ U) (t : Nat) :
    256^t*upperMass x w N t ≤
      U*(17*206^(t+1)) + 256^t*upperMass x w N (t+1) := by
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left U (parallel_sparse h (t+1)))
    (Nat.le_refl _))
  unfold hits upperMass
  rw [← total_mul, ← total_mul, ← total_mul, ← total_add]
  apply total_le
  intro i hi
  by_cases he : 256^t ≤ x i
  · rw [ite_eq_left he]
    by_cases e : x i < 256^(t+1)
    · rw [ite_eq_left e, Nat.mul_one]
      have a := Nat.mul_le_mul_right (w i) he
      rw [Nat.mul_comm (x i)] at a
      exact Nat.le_trans (Nat.le_trans a (hw i hi)) (Nat.le_add_right _ _)
    · rw [ite_eq_left (Nat.le_of_not_gt e)]
      omega
  · simp [he]

theorem finite_bound (x : Nat → Nat) (N : Nat) : ∃ B, ∀ i < N, x i < B := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨B, hb⟩ := ih
    refine ⟨max B (x n + 1), ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · omega
    · have := hb i hl
      omega

theorem reciprocal_tail {x w : Nat → Nat} {N U : Nat} (h : Parallel x N)
    (hw : ∀ i < N, w i*x i ≤ U) (t : Nat) :
    256^t * upperMass x w N t ≤ 18000*(U*206^t) := by
  obtain ⟨B,hB⟩ := finite_bound x N
  suffices ∀ d t, B ≤ t+d → 256^t * upperMass x w N t ≤ 18000*(U*206^t) from
    this B t (by omega)
  intro d
  induction d with
  | zero =>
    intro t ht
    have a : upperMass x w N t = 0 := by
      rw [upperMass, total_zero]
      intro i hi
      have ht' : t < 256^t :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) t)
      have e : ¬ 256^t ≤ x i := by have := hB i hi; omega
      simp [e]
    simp [a]
  | succ d ih =>
    intro t ht
    have rhs := ih (t+1) (by omega)
    have lhs := Nat.mul_le_mul_left 256 (mass_shell h hw t)
    rw [Nat.pow_succ 256, Nat.mul_comm (256^t), Nat.mul_assoc 256, Nat.pow_succ 206,
      ← Nat.mul_assoc U] at rhs
    rw [Nat.mul_left_comm U 17, Nat.pow_succ 206, ← Nat.mul_assoc U] at lhs
    omega

theorem small_mass {x w : Nat → Nat} {N U : Nat} (h : Parallel x N)
    (hw : ∀ i < N, w i*x i ≤ U) (t : Nat) (ht : ∀ i < N, 256^t ≤ x i) :
    256^t * total w N ≤ 18000*(U*206^t) := by
  have e : upperMass x w N t = total w N := total_congr fun i hi => ite_eq_left (ht i hi)
  rw [← e]
  exact reciprocal_tail h hw _

theorem small_mass_64 {x w : Nat → Nat} {N U : Nat} (h : Parallel x N)
    (hw : ∀ i < N, w i*x i ≤ U) (ht : ∀ i < N, 256^64 ≤ x i) :
    60 * total w N ≤ U := by
  have a := Nat.mul_le_mul_left 60 (small_mass h hw 64 ht)
  have b := Nat.mul_le_mul_right U (by decide : 60*(18000*206^64) ≤ 256^64)
  rw [Nat.mul_left_comm 60 (256^64), Nat.mul_comm U, ← Nat.mul_assoc 18000,
    ← Nat.mul_assoc 60] at a
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a b) (Nat.pow_pos (by decide))

end Collatz
