import Collatz.TritReserve
import Collatz.BarrierAbsorb

/-!
# Summing polynomially many records before enlarging the geometric base
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


theorem aggregate (r R : ℝ) (hr : 0 ≤ r) (hR : r < R) (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} (k G : ℕ) (S : Finset ℕ) (W : Finset ι)
      (F : ι → ℕ → Prop), W.card ≤ 60 * (k+1)^d →
      (∀ n ∈ S, ∃ w ∈ W, F w n) →
      (∀ w ∈ W, (((S.filter (F w)).card):ℝ) ≤
        10^30 * ((k:ℝ)+1) * (2^k * 2^G * r^k)) →
      (S.card:ℝ) ≤ A * 2^k * 2^G * R^k := by
  obtain ⟨K,hK,h⟩ := absorb r R hr hR (d+1)
  refine ⟨60 * 10^30 * K, by positivity, ?_⟩
  intro ι k G S W F hw hc hf
  let fiber (w : ι) := S.filter (F w)
  have hsub : S ⊆ W.biUnion fiber := by
    intro n hn
    obtain ⟨w,hw,hf⟩ := hc n hn
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hn,hf⟩⟩
  calc
    _ ≤ ∑ w ∈ W, ((fiber w).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _w ∈ W, 10^30 * ((k:ℝ)+1) * (2^k * 2^G * r^k) := sum_le_sum hf
    _ ≤ 60 * ((k:ℝ)+1)^d * (10^30 * ((k:ℝ)+1) * (2^k * 2^G * r^k)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
    _ = (60 * 10^30 * 2^k * 2^G) * (((k:ℝ)+1)^(d+1) * r^k) := by rw [pow_succ]; ring
    _ ≤ (60 * 10^30 * 2^k * 2^G) * (K * R^k) :=
      mul_le_mul_of_nonneg_left (h k) (by positivity)
    _ = _ := by ring

theorem finite_period_of {N : ℕ} {R : ℝ} (hr : 1/2 ≤ R) {k G lo : ℕ} (hk : k ≤ N)
    (p : ℕ → Prop) :
    (((Ico lo (lo+2^k)).filter p).card:ℝ) ≤ (2:ℝ)^N * 2^k * 2^G * R^k := by
  have h : ((Ico lo (lo+2^k)).filter p).card ≤ (2:ℕ)^k := by
    apply (card_filter_le _ _).trans
    simp
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have he : (1/2:ℝ)^N ≤ R^k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) hr _)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_right_comm, mul_right_comm ((2:ℝ)^N), ← mul_pow,
      show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem finite_period {R : ℝ} (hr : 1/2 ≤ R) {k G lo : ℕ} (hk : k ≤ 14000000)
    (p : ℕ → Prop) :
    (((Ico lo (lo+2^k)).filter p).card:ℝ) ≤ (2:ℝ)^14000000 * 2^k * 2^G * R^k :=
  finite_period_of hr hk p

end Collatz.Trit
