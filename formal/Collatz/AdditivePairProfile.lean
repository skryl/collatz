import Collatz.AdditivePairMean
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Two-summand laws from one-coordinate means
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

theorem avg_cesaro {f : ℕ → ℝ} {u : ℝ} (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun N => avg N f) atTop (𝓝 u) := by
  apply hf.cesaro.congr
  intro n
  rw [avg,div_eq_mul_inv,mul_comm]

/-- Convergence in mean absolute error for a product on each sum. -/
theorem Regular.pair_profile {I J : Type} {f : I → ℕ → ℝ} {g : J → ℕ → ℝ}
    (hf : Regular f) (hg : Regular g) (hF : Nested f) (hG : Nested g)
    (i : ℕ → I) (j : ℕ → J) {u v : ℝ}
    (hu : Tendsto (fun k => avg (k+1) (f (i k))) atTop (𝓝 u))
    (hv : Tendsto (fun k => avg (k+1) (g (j k))) atTop (𝓝 v)) :
    Tendsto (fun N => avg N (fun k => |pairAvg k (f (i k)) (g (j k)) - u*v|))
      atTop (𝓝 0) := by
  have ht := avg_cesaro (((hu.mul hv).sub_const (u*v)).abs)
  rw [sub_self,abs_zero] at ht
  have h := (hf.pair_limit hg hF hG i j).add ht
  rw [add_zero] at h
  refine squeeze_zero (fun N => ?_) (fun N => ?_) h
  · unfold avg
    positivity
  · simp only [localGap,avg,← add_div,← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => abs_sub_le _ _ _) (by positivity)

/-- For positive-input events omit the unused sample at zero. -/
noncomputable def missOnPos {I : Type} (f : I → ℕ → ℝ) (i : I) (n : ℕ) : ℝ :=
  if 0 < n then 1-f i n else 0

theorem Regular.miss_on_pos {I : Type} {f : I → ℕ → ℝ} (hf : Regular f) :
    Regular (missOnPos f) := by
  apply regular_of_step
  · intro i n
    unfold missOnPos
    split
    · exact ⟨sub_nonneg.mpr (hf.bound _ _).2, sub_le_self _ (hf.bound _ _).1⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · intro ε he
    obtain ⟨M,hM⟩ := hf.step ε he
    refine ⟨M, fun N hn i => le_trans ?_ (hM N hn i)⟩
    apply sum_le_sum
    intro n _
    by_cases hp : 0 < n
    · simp only [missOnPos,shortcut_pos hp,hp,ite_true,id_eq,sub_sub_sub_cancel_left]
      exact le_of_eq (abs_sub_comm _ _)
    · simp [show n = 0 by omega,shortcut,missOnPos]

theorem Nested.miss_on_pos {I : Type} {f : I → ℕ → ℝ} (hf : Nested f) : Nested (missOnPos f) := by
  have h {i j : I} (he : ∀ n, f i n ≤ f j n) (n : ℕ) : missOnPos f j n ≤ missOnPos f i n := by
    unfold missOnPos
    split
    · exact sub_le_sub_left (he n) _
    · exact le_rfl
  intro i j
  exact (hf i j).symm.imp h h

theorem avg_missOnPos {I : Type} {f : I → ℕ → ℝ} (hz : ∀ i, f i 0 = 0)
    (i : ℕ → I) {u : ℝ} (hu : Tendsto (fun k => avg (k+1) (f (i k))) atTop (𝓝 u)) :
    Tendsto (fun k => avg (k+1) (missOnPos f (i k))) atTop (𝓝 (1-u)) := by
  have he : Tendsto (fun k : ℕ => (1:ℝ)/↑(k+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hu).sub he
  rw [sub_zero] at h
  apply h.congr
  intro k
  have hx (n : ℕ) : missOnPos f (i k) n = (1:ℝ)-f (i k) n - if n=0 then 1 else 0 := by
    cases n <;> simp [missOnPos,hz]
  simp only [avg,hx,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_range,Nat.succ_pos,ite_true]
  rw [sub_div,sub_div,div_self (by positivity)]

end Collatz.Additive
