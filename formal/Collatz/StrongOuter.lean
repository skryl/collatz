import Collatz.StrongTrip
import Collatz.BarrierOuter

namespace Collatz.Barrier.Strong

open Finset

/-- The three-block bound, with the weights on the two intervening words
summed out. The cost of the free words is included in the full length `k`. -/
theorem outer (a : ℝ) (ha : a = 1709000051/1000000000)
    (P r₁ r₂ s₁ s₂ s₃ t₁ t₂ e B₁ B₂ D k l h t : ℕ) (hk : k = l+h+2*P)
    (h₁ : ∃ J₁ J₂ : Finset ℤ, J₁.card*J₂.card ≤ 2^D ∧
      ListOK J₁ P r₁ s₁ t₁ B₁ ∧ ListOK J₂ P r₂ s₂ t₂ B₂)
    (S : Finset ℕ) (x y z v w : ℕ → ℕ) (j : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (fun n => (v n, w n, x n, y n, z n)) (S : Set ℕ))
    (hmem : ∀ n ∈ S, v n < 2^l ∧ w n < 2^h ∧ x n ∈ slab P t₁ B₁ ∧
      y n ∈ slab P t₂ B₂ ∧ z n ∈ ending P e)
    (hct : ∀ n ∈ S, oddInputs l (v n) + oddInputs h (w n) + oddInputs P (x n) +
      oddInputs P (y n) + oddInputs P (z n) = t+e)
    (hsum : ∀ n ∈ S, high P r₁ s₁ P (x n) + high P r₂ s₂ P (y n) +
      high P P s₃ P (z n) = j (v n) (w n)) :
    ((S.card:ℝ) * a^(t+e))^4 ≤ (2:ℝ)^(D+2) * (5005/10000:ℝ)^(2*P) *
      (1+a)^(4*k+2*P) * (a^e)^2 := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨d, hd⟩ := outer_mass_of a ha₀ P r₁ r₂ s₁ s₂ s₃ P e l h t
    (slab P t₁ B₁) (slab P t₂ B₂)
    S x y z v w j hinj hmem hct hsum
  have hb := triple_bound a ha P r₁ r₂ s₁ s₂ s₃ t₁ t₂ e B₁ B₂ D d h₁
  apply (pow_le_pow_left₀ (by positivity) hd 4).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    (0:ℝ) ≤ ((1+a)^(l+h))^4)).trans_eq
  rw [show 4*k+2*P = (l+h)*4 + (4*(2*P)+2*P) by omega,
    pow_add (1+a) ((l+h)*4), pow_mul (1+a) (l+h)]
  simp only [← mul_assoc]
  ring

end Collatz.Barrier.Strong
