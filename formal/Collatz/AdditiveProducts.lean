import Collatz.AdditiveForms

/-!
# Factorization of the weights on a three-term sum
-/

namespace Collatz.Additive

open Finset

private theorem rotate (N t : ℕ) (f g h : ℕ → ℂ) :
    triple N t f g h = triple N t g h f := by
  unfold triple
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [show i+j+k = j+k+i by omega]
  split
  · ring
  · rfl

/-- Replace all three weights by their respective centers, uniformly
in the prescribed sum. -/
theorem triple_factor {N : ℕ} (hN : 1 ≤ N) (t : ℕ)
    (f g h : ℕ → ℂ) (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hf' : Small N (δ*N) (fun n => f n-u))
    (hg' : Small N (δ*N) (fun n => g n-v)) (hh' : Small N (δ*N) (fun n => h n-w)) :
    ‖triple N t f g h - u*v*w*triple N t 1 1 1‖ ≤ 3*δ*N^2 := by
  have hid : triple N t f g h - u*v*w*triple N t 1 1 1 =
      triple N t (fun n => f n-u) g h +
      triple N t (fun _ => u) (fun n => g n-v) h +
      triple N t (fun _ => u) (fun _ => v) (fun n => h n-w) := by
    simp only [triple, Pi.one_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split <;> ring
  rw [hid,rotate N t (fun _ => u) (fun n => g n-v),← rotate N t (fun n => h n-w)]
  have h₁ := triple_bound hN t _ _ _ hg hh hd hf'
  have h₂ := triple_bound hN t _ _ (fun _ => u) hh (fun _ => hu) hd hg'
  have h₃ := triple_bound hN t _ (fun _ => u) (fun _ => v) (fun _ => hu) (fun _ => hv) hd hh'
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  ring

/-- The two families of test equations use the same error and hypotheses. -/
def Factors (N : ℕ) (ε : ℝ) (f g h : ℕ → ℂ) (u v w : ℂ) : Prop :=
  (∀ t : ℕ, ‖triple N t f g h - u*v*w*triple N t 1 1 1‖ ≤ ε*N^2) ∧
  ∀ a b c r t : ℕ, 0 < a → 0 < b → 0 < c →
    ‖form N a b c r t f g h - u*v*w*form N a b c r t 1 1 1‖ ≤ ε*N^2

theorem factors {N : ℕ} (hN : 1 ≤ N) (f g h : ℕ → ℂ) (u v w : ℂ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    {ε : ℝ} (he : 0 < ε) (hf' : Small N (ε/3*N) (fun n => f n-u))
    (hg' : Small N (ε/3*N) (fun n => g n-v)) (hh' : Small N (ε/3*N) (fun n => h n-w)) :
    Factors N ε f g h u v w := by
  constructor
  · intro t
    exact (triple_factor hN t _ _ _ _ _ _ hu hv hg hh
      (by positivity : 0 ≤ ε/3) hf' hg' hh').trans_eq (by ring)
  · intro a b c r t ha hb hc
    exact (form_factor N a b c r t ha hb hc _ _ _ _ _ _ hu hv hg hh
      (by positivity : 0 ≤ ε/3*N) hf' hg' hh').trans_eq (by ring)

end Collatz.Additive
