import Collatz.Drift
import Collatz.Tail

/-!
Track the contribution of each individual +1 at the terminal cut. Three
times the contribution, times the height where it was injected, is at most
the entire scaled output. Summing this estimate is useful on sparse paths.
-/
namespace Collatz

theorem bias_weights (n k : Nat) :
    ∃ w : Nat → Nat, total w k = 3*bias n k ∧
      ∀ i < k, w i * orbit n i ≤ 2^k * orbit n k := by
  induction k with
  | zero => exact ⟨fun _ => 0, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, bound⟩ := ih
    let p := orbit n k % 2
    let a := 3^p
    let last := p*(3*2^k)
    have h : 2^(k+1)*orbit n (k+1) = a*(2^k*orbit n k) + p*2^k := by
      rw [affine, affine n k, odds, bias, Nat.pow_add]
      unfold a p
      rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e
      · simp [e]
      · simp only [e, Nat.one_ne_zero, ↓reduceIte, Nat.pow_one, Nat.one_mul]
        rw [Nat.mul_right_comm (3^_) 3 n]
        omega
    let v (i : Nat) := if i = k then last else a*w i
    have e : total v k = a*total w k := by
      rw [← total_mul]
      exact total_congr fun i hi => ite_eq_right (Nat.ne_of_lt hi)
    refine ⟨v, ?_, ?_⟩
    · rw [total, e, hw, show v k = last by simp [v], bias]
      unfold last a p
      rcases Nat.mod_two_eq_zero_or_one (orbit n k) with hp|hp <;> simp [hp] <;> omega
    · intro i hi
      rw [h]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · simp only [v, ↓reduceIte, last, a, p]
        rcases Nat.mod_two_eq_zero_or_one (orbit n i) with hp|hp <;>
          simp [hp, Nat.mul_assoc]
      · rw [show v i = a*w i from ite_eq_right (Nat.ne_of_lt lt), Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left a (bound i lt)) (Nat.le_add_right _ _)

/-- A relative bound on all additive terms. There is no dependence on k
    outside the displayed terminal quantities. -/
theorem correction_bound {n k : Nat} (h : Parallel (orbit n) k)
    (t : Nat) (ht : ∀ i < k, 256^t ≤ orbit n i) :
    256^t * (3*bias n k) ≤ 18000*((2^k*orbit n k)*206^t) := by
  obtain ⟨w,e,g⟩ := bias_weights n k
  rw [← e]
  exact small_mass h g _ ht

theorem bounded_distortion {n k : Nat} (h : Parallel (orbit n) k)
    (ht : ∀ i < k, 256^64 ≤ orbit n i) :
    179*(2^k*orbit n k) ≤ 180*(3^(odds n k)*n) := by
  obtain ⟨w,e,g⟩ := bias_weights n k
  have a := small_mass_64 h g ht
  rw [e] at a
  have := affine n k
  omega

end Collatz
