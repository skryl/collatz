import Collatz.StrongPassSharp
import Collatz.StrongTransferLanding
import Collatz.StrongTransferPowers

/-!
# Uniform passage at the local rate
-/

namespace Collatz.Barrier.Strong.Sharp

open Finset Collatz.Descent
open scoped Classical

theorem uniform_avoidance (h : Rate) (r : ℝ) (hr : 9657251/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  Plan.uniform_avoidance tuned certificate h r hr

theorem uniform_landing (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (128*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((9657251/10000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  landing_of_avoidance h le_rfl (fun X => 128*(X.log2+1)) (uniform_avoidance h) c hc

theorem barrier_power (h : Rate) (a : ℝ) (ha : 0 < a)
    (hr : (9657251/10000000:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (Deadline.stalled B X).card * (B:ℝ)^a ≤ K * X :=
  Plan.barrier_power tuned certificate h a ha hr

theorem barrier_adaptive (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (Deadline.stalled B X).card * (B:ℝ)^(100631/2000000:ℝ) ≤ K * X :=
  barrier_power h _ (by norm_num)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) local_gain)

end Collatz.Barrier.Strong.Sharp
