import Collatz.ClockBase
import Collatz.ClockSchedule
import Collatz.ClockScale

/-!
# Propagation of Gaussian clock errors
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


/-- Error after removing the deterministic centering. -/
noncomputable def discrepancy (F : ℝ → ℕ → ℝ) (h v c u : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  |avg N (F (θ-u*c*bits N)) - model h v u (bits N) θ|

private theorem average_gap (k : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1)
    {E : ℝ} (he : 0 ≤ E)
    (h : ∀ w < 2^k, 5 * oddInputs k w ≤ 3*k → |f w - g w| ≤ E) :
    |avg (2^k) f - avg (2^k) g| ≤ E + (99/100:ℝ)^k := by
  apply le_trans _ (avg_upper k (fun w => |f w - g w|) (fun w => ?_) he h)
  · rw [avg, avg, avg, ← sub_div, ← sum_sub_distrib, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((2:ℕ)^k))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  exact ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨
    (sub_le_self _ (hg w).1).trans (hf w).2, (sub_le_self _ (hf w).1).trans (hg w).2⟩⟩

/-- Bound the discrepancy at the current sample by a bound at
all the smaller good samples and two explicit comparison errors. -/
theorem comparison {F : ℝ → ℕ → ℝ} {R V N k t : ℕ} {a b c h u v θ E C : ℝ}
    (hf : Test R (u*a) (u*b) F) (hh : h ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v)
    (hr : R ≤ V) (hn : 0 < N) (hk : 128 ≤ k) (hfit : V+t+2*k+1 ≤ bits N)
    (he : 0 ≤ E) (hyp : ∀ Y : ℕ, 0 < Y → V ≤ bits Y →
      bits Y ≤ bits N-k/32+1 → ∀ φ : ℝ, discrepancy F h v c u Y φ ≤ E)
    (hm : ∀ y : ℕ → ℝ, (∀ w < 2^k, 0 ≤ y w) →
      (∀ w < 2^k, |y w - ((bits N:ℝ)-k+(Real.log 3/Real.log 2)*oddInputs k w)| ≤ 2) →
      |avg (2^k) (fun w => model h v u (y w)
        (θ+u*((a*k+b*oddInputs k w) - c*((bits N:ℝ)-y w)))) - model h v u (bits N) θ| ≤
        C / Real.sqrt (bits N)) :
    discrepancy F h v c u N θ ≤
      E + (3/(2:ℝ)^k + (∑ j ∈ range k, Digit.total t j) +
        (99/100:ℝ)^k + C / Real.sqrt (bits N)) := by
  have hlow : 2^(bits N-1) ≤ N := Nat.log2_self_le hn.ne'
  have high : N ≤ 2^(bits N) := ((Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)).le
  obtain ⟨M,hM,hl,hu,hY⟩ := schedule _ V N k t hlow high (by omega) hfit
  let Y (w : ℕ) := 3^(oddInputs k w)*(2^t*M)
  let y (w : ℕ) := (bits (Y w):ℝ)
  let φ (w : ℕ) := θ+u*((a*k+b*oddInputs k w) - c*((bits N:ℝ)-y w))
  let f (w : ℕ) := avg (Y w) (F (θ-u*c*bits N+(u*a*k+u*b*oddInputs k w)))
  let g (w : ℕ) := model h v u (y w) (φ w)
  have hf' : ∀ w, f w ∈ Set.Icc (0:ℝ) 1 := fun _ => avg_bound _ _ (hf.bound _)
  have hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1 := fun w =>
    model_bound hh hv (Nat.cast_nonneg _)
  have he' : |avg (2^k) f - avg (2^k) g| ≤ E + (99/100:ℝ)^k := by
    apply average_gap k f g hf' hg he
    intro w _ h
    obtain ⟨hw,hw'⟩ := hY (oddInputs k w) h
    have hp : 0 < Y w := (Nat.two_pow_pos V).trans_le hw
    have hv' : V ≤ bits (Y w) := by
      exact ((Nat.le_log2 hp.ne').mpr hw).trans (Nat.le_succ _)
    have hb : bits (Y w) ≤ bits N-k/32+1 := by
      apply Nat.succ_le_succ
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le hp.ne').trans hw')
    have heq : θ-u*c*bits N+(u*a*k+u*b*oddInputs k w) =
        φ w-u*c*bits (Y w) := by unfold φ y; ring
    unfold f
    rw [heq]
    exact hyp _ hp hv' hb (φ w)
  have hm' : |avg (2^k) g - model h v u (bits N) θ| ≤ C / Real.sqrt (bits N) :=
    hm y (fun _ _ => Nat.cast_nonneg _)
      (fun w _ => rank_error N k t M w ((Nat.two_pow_pos _).trans_le hM) hl hu)
  have ha : |avg N (F (θ-u*c*bits N)) - avg (2^k) f| ≤
      3/(2:ℝ)^k + ∑ j ∈ range k, Digit.total t j :=
    clock_step hf _ N k t M ((Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right hr k)).trans hM) hl hu
  unfold discrepancy
  apply (abs_sub_le _ (avg (2^k) f) _).trans
  apply (add_le_add ha ((abs_sub_le _ (avg (2^k) g) _).trans
    (add_le_add he' hm'))).trans_eq
  ring

end Collatz.Clock
