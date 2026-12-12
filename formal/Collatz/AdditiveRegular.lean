import Collatz.AdditiveLabel
import Collatz.PhaseGrid

/-!
# Bounded families stable under fixed dyadic and ternary dilations
-/

namespace Collatz.Additive

open Mean Passage Finset

structure Regular {ι : Type} (f : ι → ℕ → ℝ) : Prop where
  bound : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1
  dilate : ∀ (a b r : ℕ) (ε : ℝ), 0 < ε →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ι,
      (∑ n ∈ range N, |f i ((2^a*3^b)*n+r) - f i n|) ≤ ε*N

theorem regular_of_step {ι : Type} {f : ι → ℕ → ℝ} (hb : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1)
    (hs : Near f shortcut id) : Regular f :=
  ⟨hb, hs.dilate hb⟩

theorem Regular.step {ι : Type} {f : ι → ℕ → ℝ} (h : Regular f) :
    Near f shortcut id := by
  have h₁ (r : ℕ) : Near f (fun n => 2*n+r) id := by
    simpa only [pow_one, pow_zero, Nat.mul_one] using!
      (show Near f (fun n => (2^1*3^0)*n+r) id from h.dilate 1 0 r)
  have h₂ : Near f (fun n => 3*n+2) id := by
    simpa only [pow_one, pow_zero, Nat.one_mul] using!
      (show Near f (fun n => (2^0*3^1)*n+2) id from h.dilate 0 1 2)
  apply near_even_odd
  · simpa only [shortcut_even, id_eq, Nat.add_zero] using! (h₁ 0).symm
  · simpa only [shortcut_odd, id_eq] using! h₂.trans (h₁ 1).symm

theorem regular_label (B : ℕ) : Regular (fun f : {f // Label B f} => f.val) :=
  regular_of_step (fun f => f.property.bound) (near_label B)

end Collatz.Additive
