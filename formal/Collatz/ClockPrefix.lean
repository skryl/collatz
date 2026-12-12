import Collatz.ClockCenter
import Collatz.Coverage

/-!
# A fixed binary prefix for conditional first-visit probabilities
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


/-- A single prefix fraction works for every precision. Every child
sample covers enough ranks for a lower Gaussian tail estimate. -/
theorem prefix_schedule :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ (R Y₀ : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ X : ℕ in atTop, let k := prefixLength q X
      ∃ t M : ℕ, 2^(R+k) ≤ M ∧ 2^k*(2^t*M) ≤ X ∧ X < 2^k*(2^t*(M+1)) ∧
        k ≤ bits X ∧
        (∀ g : ℕ, Y₀ ≤ 3^g*(2^t*M) ∧ bits X ≤ 4*bits (3^g*(2^t*M))) ∧
        3/(2:ℝ)^k + (∑ j ∈ range k, Digit.total t j) ≤ ε := by
  obtain ⟨C,hc,k₀,hk₀⟩ := power_error 1
  let c : ℕ := 100^(10*(1+1))
  let q := 4*(c+2)
  have hq : 2 ≤ q := by unfold q; omega
  refine ⟨q,hq,?_⟩
  intro R Y₀ ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (C/ε)
  let L := (32+k₀+K)*q + 2*(Y₀+R+2)
  filter_upwards [eventually_ge_atTop (2^L : ℕ)] with X hX
  have hx := (Nat.two_pow_pos _).trans_le hX
  have hl := (Nat.le_log2 hx.ne').mpr hX
  let k := prefixLength q X
  have hk : 32+k₀+K ≤ k := (Nat.le_div_iff_mul_le (show 0 < q by omega)).mpr
    ((Nat.le_add_right _ _).trans hl)
  let V := bits X / 2
  let t := c*k
  have hf : 4 * (t+2*k) ≤ X.log2 := by
    rw [show 4 * (t+2*k) = q*k by unfold q t; ring]
    exact Nat.mul_div_le _ _
  have hv : V+t+2*k+1 ≤ bits X := by unfold V bits; unfold L at hl; omega
  have hr : R ≤ V := by unfold V bits; unfold L at hl; omega
  have hlow : 2^(bits X-1) ≤ X := Nat.log2_self_le hx.ne'
  have high : X ≤ 2^(bits X) := ((Nat.log2_lt hx.ne').mp (Nat.lt_succ_self _)).le
  obtain ⟨M,hm,h₁,h₂,_⟩ := schedule _ V X k t hlow high (by omega) hv
  refine ⟨t,M,(Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hr k)).trans hm,
    h₁,h₂,by omega,?_,?_⟩
  · intro g
    have hM : 0 < M := (Nat.two_pow_pos _).trans_le hm
    have hy : 2^V ≤ 3^g*(2^t*M) := by
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^g))
      apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t))
      exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right V k)).trans hm
    have hb := (Nat.le_log2 ((Nat.two_pow_pos V).trans_le hy).ne').mpr hy
    constructor
    · have hY : Y₀ ≤ V := by unfold V bits; unfold L at hl; omega
      exact (hY.trans Nat.lt_two_pow_self.le).trans hy
    · unfold V bits at hb
      unfold bits
      omega
  · have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
    have hk' := hk₀ k (by omega)
    rw [pow_one] at hk'
    apply (le_add_of_nonneg_right (by positivity : 0 ≤ (99/100:ℝ)^k)).trans
    apply hk'.trans
    apply (div_le_iff₀ hp).mpr
    have hK' := (div_lt_iff₀ he).mp hK
    rw [mul_comm]
    exact hK'.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show K ≤ k by omega)) he.le)

end Collatz.Clock
