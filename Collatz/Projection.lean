import Collatz.Sum

/-!
Nonnegative form of the single projection inequality. Each fiber is a list
of fine residues reducing to the same coarse residue. Work with integer
weights and clear the common denominator of the two bounds.
-/
namespace Collatz

theorem projection_square (x y z D : Nat) (h : x ≤ D*y) :
    x*y + 2*D*y*z ≤ D*y^2 + D*z^2 + 2*x*z := by
  by_cases e : y ≤ z
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
    grind
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge e)
  have a := Nat.mul_le_mul_right k h
  by_cases f : x ≤ D*k
  · have b := Nat.mul_le_mul_right k f
    grind
  · have b := Nat.mul_le_mul_right z (Nat.le_of_not_ge f)
    grind

/-- On this fiber, den*f <= D*g pointwise and den*mean(f) <= R*mean(g).
    In normalized notation the bound is
      den*mean(fg) <= 2 R mean(g)^2 + D (mean(g^2) - mean(g)^2). -/
theorem projection_fiber {f g : Nat → Nat} {n den D R : Nat} (pos : 0 < n)
    (fine : ∀ i < n, den*f i ≤ D*g i)
    (coarse : den*total f n ≤ R*total g n) :
    den*n*total (fun i => f i*g i) n + D*(total g n)^2 ≤
      D*n*total (fun i => (g i)^2) n + 2*R*(total g n)^2 := by
  let s := total g n
  have p : ∀ i < n,
      den*n^2*(f i*g i) + (2*D*n*s)*g i ≤
      D*n^2*(g i)^2 + D*s^2 + (2*den*n*s)*f i := by
    intro i hi
    have h : n*den*f i ≤ D*(n*g i) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm D]
      exact Nat.mul_le_mul_left n (fine _ hi)
    have a := projection_square _ _ s _ h
    grind
  have a := total_le p
  rw [total_add, total_mul, total_mul, total_add, total_add, total_mul, total_const,
    total_mul] at a
  have b := Nat.mul_le_mul_left (2*n*s) coarse
  dsimp only [s] at a b
  apply Nat.le_of_mul_le_mul_left _ pos
  grind

end Collatz
