import Collatz.PhaseRow

/-!
# The ternary change of scale as an endpoint-preserving shift

Passing from three times the sample length to the original length
increases the odd count by one and leaves the observed endpoint fixed,
up to a uniformly small error in arbitrary bounded tests.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean
open scoped Classical

noncomputable def pathSum (N k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ range N, F (shortcut^[k] n) (oddInputs k n)

def Raised (F : ℕ → ℕ → ℝ) (y r : ℕ) := F y (r+1)

private theorem read_three {t k n i : ℕ} (hk : t ≤ k) (hi : i < 3)
    (h₂ : BalancedMerger t 3 (2*n)) (h₃ : BalancedMerger t 3 (3*n)) :
    shortcut^[k] (i+3*n) = shortcut^[k] n ∧
    oddInputs k (i+3*n) + 1 = oddInputs k n := by
  have h₂' : BalancedMerger (k+1) 3 (2*n) := by
    convert h₂.add_steps (k+1-t) using 1
    omega
  have h₃' : BalancedMerger k 3 (3*n) := by
    convert h₃.add_steps (k-t) using 1
    omega
  have he := h₂' 1 (by decide)
  simp only [iterate_succ_apply,oddInputs,shortcut_even,shortcut_odd,
    Nat.mul_mod_right,Nat.mul_add_mod,Nat.mod_eq_of_lt (show 1 < 2 by decide), Nat.add_zero] at he
  obtain ⟨hᵢ,hᵢ'⟩ := h₃' i hi
  obtain ⟨hu,hv⟩ := h₃' 2 (by decide)
  rw [Nat.add_comm i,hᵢ,hᵢ',← hu,← hv]
  exact ⟨he.2,he.1⟩

private noncomputable def badMerge (t n : ℕ) : ℝ :=
  if BalancedMerger t 3 n then 0 else 1

private theorem badMerge_mem (t n : ℕ) : badMerge t n ∈ Set.Icc (0:ℝ) 1 := by
  unfold badMerge
  split <;> simp

private theorem badMerge_sum {a : ℕ} (ha : 0 < a) (t M : ℕ) :
    (∑ n ∈ range M, badMerge t (a*n)) ≤
      2^t + (a:ℝ)*M*(1-(count (BalancedMerger t 3) (2^t) : ℝ)/2^t) := by
  have hs : (∑ n ∈ range M, badMerge t (a*n)) ≤ ∑ n ∈ range (a*M), badMerge t n := by
    rw [Digit.split_sum]
    simpa only [zero_add] using
      single_le_sum (f := fun u => ∑ n ∈ range M, badMerge t (u+a*n))
        (fun _ _ => sum_nonneg fun _ _ => (badMerge_mem _ _).1) (mem_range.mpr ha)
  refine hs.trans ?_
  simpa only [Nat.cast_zero,zero_add,one_mul,Nat.cast_mul] using
    sum_merger_error 0 t 3 (a*M) (badMerge t) (badMerge_mem t)
      (fun _ _ h => ite_eq_left h)

private theorem path_triple {t k : ℕ} (hk : t ≤ k) (M : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ y r, F y r ∈ Set.Icc (0:ℝ) 1) :
    |pathSum (3*M) k (Raised F) - 3 * pathSum M k F| ≤
      6 * 2^t + 15*M*(1-(count (BalancedMerger t 3) (2^t) : ℝ)/2^t) := by
  let e := fun n => badMerge t (2*n) + badMerge t (3*n)
  have he (i n : ℕ) (hi : i < 3) :
      |Raised F (shortcut^[k] (i+3*n)) (oddInputs k (i+3*n)) -
        F (shortcut^[k] n) (oddInputs k n)| ≤ e n := by
    obtain ⟨hl,hu⟩ := hF (shortcut^[k] n) (oddInputs k n)
    obtain ⟨ha,hb⟩ := hF (shortcut^[k] (i+3*n)) (oddInputs k (i+3*n)+1)
    unfold Raised e badMerge
    split_ifs with h₂ h₃
    · obtain ⟨hx,hy⟩ := read_three hk hi h₂ h₃
      rw [hx,hy,sub_self,abs_zero,add_zero]
    all_goals rw [abs_le]; constructor <;> linarith
  have hs : |pathSum (3*M) k (Raised F) - 3 * pathSum M k F| ≤
      ∑ _ ∈ range 3, ∑ n ∈ range M, e n := by
    have h₁ : 3 * pathSum M k F = ∑ _ ∈ range 3, pathSum M k F := by simp
    rw [h₁,pathSum,Digit.split_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [pathSum,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => he i n (mem_range.mp hi))
  refine hs.trans ?_
  simp only [e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  have hu := badMerge_sum (by decide : 0 < 2) t M
  have hv := badMerge_sum (by decide : 0 < 3) t M
  simp only [Nat.cast_ofNat] at hu hv
  linarith only [hu,hv]

private theorem path_remainder (N k : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ y r, F y r ∈ Set.Icc (0:ℝ) 1) :
    |pathSum N k F - pathSum (3*(N/3)) k F| ≤ 2 := by
  generalize he : N/3 = M
  have ha : 3*M+N%3 = N := by rw [← he,Nat.div_add_mod]
  rw [← ha]
  rw [pathSum,pathSum,sum_range_add,add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg (fun _ _ => (hF _ _).1))]
  refine (sum_le_sum (fun _ _ => (hF _ _).2)).trans ?_
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (show N%3 ≤ 2 by omega)

theorem path_shift {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ F : ℕ → ℕ → ℝ,
    (∀ y r, F y r ∈ Set.Icc (0:ℝ) 1) →
    |pathSum (N+1) k (Raised F) - 3 * pathSum ((N+1)/3) k F| ≤ ε*N := by
  obtain ⟨C,hC,hC'⟩ := balancedMerger_tail
  obtain ⟨m,hm⟩ := exists_nat_gt (30 * (C * (1+((3:ℕ).log2:ℝ))) / ε)
  have hmp : (0:ℝ) < m := lt_trans (by positivity) hm
  let t := m^2
  have ht : 15*(1-(count (BalancedMerger t 3) (2^t) : ℝ)/2^t) ≤ ε/2 := by
    have hh := hC' t 3
    rw [show Real.sqrt t = (m:ℝ) by unfold t; rw [Nat.cast_pow,Real.sqrt_sq hmp.le]] at hh
    apply le_of_mul_le_mul_left _ hmp
    linarith only [hh,(div_lt_iff₀ he).mp hm]
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(2+6*(2:ℝ)^t)/ε)
  refine ⟨t+L,?_⟩
  intro N hN k hk F hF
  let M := (N+1)/3
  have h₁ := path_triple (show t ≤ k by omega) M F hF
  have h₂ := path_remainder (N+1) k (Raised F) (fun _ _ => hF _ _)
  refine (abs_sub_le _ (pathSum (3*M) k (Raised F)) _).trans ((add_le_add h₂ h₁).trans ?_)
  have ha := (div_lt_iff₀ he).mp (hL.trans_le
    (Nat.cast_le.mpr (show L ≤ N by omega)))
  have hb := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) M)
  have hc := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show M ≤ N by unfold M; omega)) he.le
  linarith only [ha,hb,hc]

end Collatz.Phase
