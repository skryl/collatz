import Collatz.CarryShare
import Collatz.CarryMain

/-!
# Arbitrarily long low-cost laws on source class two

Apply the finite carry estimate to the adaptive draws. The expected
excess over the nominal budget per draw tends to zero. The root
congruence is exactly uniform at every finite date.
-/

namespace Collatz.Carry
open Finset

theorem cheap_blocks {L A : ℕ} (h : Admissible L A) (ε : ℝ) (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∑ i ∈ range (3^(k*L)), (minCost (k*L) (3*i+2) : ℝ)) ≤
        (3:ℝ)^(k*L) * ((A:ℝ)/L + ε) * (k*L : ℕ) := by
  let g : Adaptive.Setup := ⟨L,A,h⟩
  have ht := g.tax_pos
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (by have := h.1; omega)
  obtain ⟨k₀, hk₀⟩ := first_small g.stages (q := g.q) (L := L) rfl
    g.depth_pos g.theta_pos g.theta_lt g.runs (ε*L/g.tax) (by positivity)
  refine ⟨k₀+1, ?_⟩
  intro k hk
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm := (div_le_iff₀ hk').mp (hk₀ () k (by omega))
  rw [div_mul_eq_mul_div] at hm
  replace hm := (le_div_iff₀ ht).mp hm
  apply (g.total_bound k).trans
  rw [mul_assoc ((3:ℝ)^(k*L)),Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (k:ℝ)*A + ε*L*k := add_le_add_right (by rw [mul_comm]; exact hm) _
    _ = _ := by
      rw [add_mul, mul_left_comm ((A:ℝ)/L) k, div_mul_cancel₀ _ hL.ne']
      ring

theorem cheap_in_mean {L A : ℕ} (h : Admissible L A) (ε : ℝ) (he : 0 < ε) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤
      (3:ℝ)^n * ((A:ℝ)/L + ε) * n := by
  obtain ⟨k₀,hk₀⟩ := cheap_blocks h ε he
  let k := k₀+n₀
  exact ⟨k*L, (show n₀ ≤ k by unfold k; omega).trans
    (Nat.le_mul_of_pos_right k (by have := h.1; omega)), hk₀ k (by unfold k; omega)⟩

end Collatz.Carry
