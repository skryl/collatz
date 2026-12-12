import Collatz.Trace
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing a sparse set of reciprocals

An explicit dyadic estimate gives a uniform tail bound. Every sum is
finite, so the argument also works for a different set at every depth.
-/

namespace Collatz.Trace

open Finset

def Packed (A : Finset ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S ⊆ A, (∀ x ∈ S, 2^n ≤ x ∧ x < 2^(n+1)) →
    (S.card : ℝ) ≤ 3 * (49/25 : ℝ)^n

private theorem single_octave {A : Finset ℕ} (hp : Packed A)
    (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hs : S ⊆ A)
    (hr : ∀ x ∈ S, 2^n ≤ x ∧ x < 2^(n+1)) :
    (∑ x ∈ S, (1:ℝ)/x) ≤ 3 * (49/50 : ℝ)^n := by
  calc
    _ ≤ ∑ _x ∈ S, (1:ℝ)/2^n := by
      apply sum_le_sum
      intro x hx
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (hr x hx).1
    _ = (S.card : ℝ) / 2^n := by simp [div_eq_mul_inv]
    _ ≤ (3 * (49/25 : ℝ)^n) / 2^n :=
      div_le_div_of_nonneg_right (hp n hn S hs hr) (by positivity)
    _ = _ := by rw [mul_div_assoc, ← div_pow]; norm_num

private theorem reciprocal_sum_fin {A : Finset ℕ} (hp : Packed A)
    (k n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hs : S ⊆ A)
    (hlo : ∀ x ∈ S, 2^n ≤ x) (hhi : ∀ x ∈ S, x < 2^(n+k)) :
    (∑ x ∈ S, (1:ℝ)/x) ≤ 150 * (49/50 : ℝ)^n := by
  induction k generalizing n S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => (hhi x hx).not_ge (hlo x hx)
    rw [he, sum_empty]
    positivity
  | succ k ih =>
    let P : ℕ → Prop := fun x => x < 2^(n+1)
    let : DecidablePred P := fun x => Nat.decLt _ _
    have ht := single_octave hp n hn (S.filter P) ((filter_subset P S).trans hs)
      (fun x hx => ⟨hlo x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    have hu := ih (n+1) (by omega) (S.filter (fun x => ¬ P x))
      ((filter_subset _ S).trans hs)
      (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
      (fun x hx => by rw [show n+1+k=n+(k+1) by omega]; exact hhi x (mem_filter.mp hx).1)
    rw [← sum_filter_add_sum_filter_not S P]
    apply (add_le_add ht hu).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem reciprocal_sum {A : Finset ℕ} (hp : Packed A)
    (n : ℕ) (hn : 0 < n) (hlo : ∀ x ∈ A, 2^n ≤ x) :
    (∑ x ∈ A, (1:ℝ)/x) ≤ 150 * (49/50 : ℝ)^n := by
  apply reciprocal_sum_fin hp (A.sup id) n hn A (by rfl) hlo
  intro x hx
  have h : x ≤ A.sup id := le_sup (f := id) hx
  exact lt_of_le_of_lt (h.trans (Nat.le_add_left _ _)) Nat.lt_two_pow_self

theorem uniform_reciprocal_tail {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ A : Finset ℕ, Packed A → (∀ x ∈ A, N ≤ x) →
      (∑ x ∈ A, (1:ℝ)/x) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 150 by positivity)
    (show (49/50:ℝ) < 1 by norm_num)
  refine ⟨2^(k+1), ?_⟩
  intro A hp hlo
  apply (reciprocal_sum hp (k+1) (by omega) hlo).trans_lt
  rw [pow_succ]
  linarith only [hk, he]

end Collatz.Trace
