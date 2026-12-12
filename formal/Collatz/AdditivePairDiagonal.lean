import Collatz.AdditivePairForm
import Collatz.AdditivePairRows
import Collatz.AdditivePacking

/-!
# Two-term equations with thresholds depending on the sum
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

private theorem norm_cast_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖(x:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

theorem pairWeight_cast (N a b r t : ℕ) (f g : ℕ → ℝ) :
    (pairWeight N a b r t f g : ℂ) =
      pairForm N a b r t (fun i => f i) (fun j => g j) := by
  simp [pairWeight,pairForm,apply_ite]

private theorem pairGap_eq (N a b r t : ℕ) (f g : ℕ → ℝ) :
    pairGap N a b r t f g =
      ‖pairForm N a b r t (fun i => f i) (fun j => g j) -
        (avg N f:ℂ)*avg N g*pairForm N a b r t 1 1‖ := by
  unfold pairGap
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_mul, pairWeight_cast, pairWeight_cast]
  simp only [Pi.one_apply,Complex.ofReal_one]
  rfl

/-- The estimate holds simultaneously on every progression of targets and with
arbitrary choices from the two families, one pair of choices for each target. -/
theorem Regular.diagonal {I J : Type} {f : I → ℕ → ℝ} {g : J → ℕ → ℝ}
    (hf : Regular f) (hg : Regular g) (hF : Nested f) (hG : Nested g)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a b c r t : ℕ), 0 < a → 0 < b → 0 < c →
      ∀ (i : ℕ → I) (j : ℕ → J),
      (∑ k ∈ range N, pairGap N a b r (c*k+t) (f (i k)) (g (j k))) ≤ ε*N^2 := by
  obtain ⟨δ,hd,hpack⟩ := packed_rows ε he
  have hu : 0 < δ/2 := by positivity
  filter_upwards [hf.approx.bound _ hu,hg.approx.bound _ hu] with N h₁ h₂
  intro a b c r t ha hb hc i j
  refine hpack N (fun s => avg N (f (i s))) (fun s => avg N (g (j s)))
    (fun s k => pairGap N a b r (c*k+t) (f (i s)) (g (j s)))
    (fun s => hf.approx.center _ _) (fun s => hg.approx.center _ _)
    (fun s k => abs_nonneg _) ?_ ?_
  · intro s
    have h := pair_form_factor N a b c r t ha hb hc
      (fun n => f (i s) n) (fun n => g (j s) n) (avg N (f (i s))) (avg N (g (j s)))
      (norm_cast_le (hf.approx.center _ _)) (fun n => norm_cast_le (hg.bound _ n))
      (by positivity : 0 ≤ δ/2*N) (h₁ (i s)) (h₂ (j s))
    simp_rw [pairGap_eq]
    exact h.trans_eq (by ring)
  · intro s k
    exact hF.gap hG hf.bound hg.bound _ _ _ _ _ ha hb (i k) (i s) (j k) (j s)

end Collatz.Additive
