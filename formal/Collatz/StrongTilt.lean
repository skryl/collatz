import Collatz.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A second tilt on two disjoint segments of the shortcut parity word

A start in one binary period is determined by the five parity words
before, in, between and after the segments. Summing over all tuples
therefore bounds the joint exponential weight without a loss.
-/

namespace Collatz.Barrier.Strong

open Finset

private theorem join_words {b v x y : ℕ} (h : parityWord b x = parityWord b y)
    (h' : parityWord v (shortcut^[b] x) = parityWord v (shortcut^[b] y)) :
    parityWord (b + v) x = parityWord (b + v) y := by
  funext i
  by_cases hi : i.val < b
  · exact congrFun h ⟨i.val, hi⟩
  · have he := congrArg Fin.val (congrFun h' ⟨i.val - b, by omega⟩)
    change shortcut^[i.val - b] (shortcut^[b] x) % 2 =
      shortcut^[i.val - b] (shortcut^[b] y) % 2 at he
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : b ≤ i.val)] at he
    exact Fin.ext he

private noncomputable def mass (n : ℕ) (a : ℝ) (w : Fin n → Fin 2) : ℝ :=
  a ^ ∑ i, (w i).val

private theorem mass_sum (n : ℕ) (a : ℝ) : ∑ w, mass n a w = (1 + a) ^ n := by
  simp only [mass, ← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin 2) => a ^ i.val)]
  simp [Fin.sum_univ_two]

/-- Each odd input carries a weight `a` and an additional weight `c`
inside either of the selected segments. The interval may be translated. -/
theorem segment_weight (k i u j v : ℕ) (hi : i+u ≤ j) (hj : j+v ≤ k)
    (lo : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, lo ≤ x ∧ x < lo + 2^k)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ x ∈ S, a ^ oddInputs k x *
      c ^ (oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x))) ≤
      (1+a)^k * ((1+a*c)/(1+a))^(u+v) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
  let F := fun x => (parityWord i x, parityWord u (shortcut^[i] x),
    parityWord b (shortcut^[i+u] x), parityWord v (shortcut^[i+u+b] x),
    parityWord l (shortcut^[i+u+b+v] x))
  have hinj : Set.InjOn F (S : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨hx₁,hx₂⟩ := hS x hx
    obtain ⟨hy₁,hy₂⟩ := hS y hy
    simp only [F, Prod.mk.injEq] at he
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
    apply (modEq_of_parityWord_eq
      (join_words (join_words (join_words (join_words h₁ h₂) h₃) h₄) h₅)).eq_of_abs_lt
    rw [abs_lt]
    omega
  let W := fun t : (Fin i → Fin 2) × (Fin u → Fin 2) × (Fin b → Fin 2) ×
      (Fin v → Fin 2) × (Fin l → Fin 2) =>
    mass i a t.1 * (mass u (a*c) t.2.1 * (mass b a t.2.2.1 *
      (mass v (a*c) t.2.2.2.1 * mass l a t.2.2.2.2)))
  calc
    _ = ∑ w ∈ S.image F, W w := by
      rw [sum_image hinj]
      refine sum_congr rfl fun x _ => ?_
      simp only [F, W, mass, ← oddInputs_eq_sum_parityWord, oddInputs_add_steps,
        pow_add, mul_pow]
      ring
    _ ≤ ∑ w, W w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
        dsimp [W, mass]
        positivity
    _ = (1+a)^i * ((1+a*c)^u * ((1+a)^b * ((1+a*c)^v * (1+a)^l))) := by
      simp only [W, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, mass_sum]
    _ = _ := by
      rw [div_pow, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
      have hpos : (1+a)^u ≠ 0 := by positivity
      have hpos' : (1+a)^v ≠ 0 := by positivity
      field_simp

end Collatz.Barrier.Strong
