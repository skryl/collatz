import Collatz.CutTailRoots
import Collatz.CutResidual

/-!
# From a shared label to a large correction with a prescribed first gap
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

theorem Large.limit {a y : ℕ} {x : ℝ} (h : Large a x y) :
    2^a*(x+1) < 3^a := by
  induction h with
  | @nil a y x hx =>
    have hp : (2:ℝ)^a ≤ 3^a := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact (mul_lt_of_lt_one_right (by positivity : 0 < (2:ℝ)^a) (by linarith : x+1<1)).trans_le hp
  | @step a e y z x he _ _ ih =>
    by_cases hx : 0 ≤ x
    · have hl : (2:ℝ) ≤ 2^e := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hx)
        (by positivity : 0 ≤ (2:ℝ)^a)
      unfold child at ih
      rw [pow_succ,pow_succ]
      linarith only [ih,hh]
    · have hp : (2:ℝ)^(a+1) ≤ 3^(a+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact (mul_lt_of_lt_one_right (by positivity : 0 < (2:ℝ)^(a+1))
        (by linarith : x+1<1)).trans_le hp

theorem Large.halve {a y : ℕ} {x : ℝ} (h : Large a (2*x) (2*y)) :
    Large a x y := by
  cases h with
  | nil hn => exact .nil (by linarith)
  | @step _ e _ z _ he hy hz =>
    refine Large.step (e:=e+1) (z:=z) (by omega) ?_ ?_
    · rwa [pow_succ 2 e,mul_assoc]
    · simpa [child,pow_succ,mul_assoc] using hz

/-- Cleared homogeneous error of the first t shortcut steps. -/
def Exceeds (t n : ℕ) (x : ℝ) : Prop :=
  (3:ℝ)^oddInputs t n*n + 2^t*x < 2^t*shortcut^[t] n

private theorem undo_odd {t n : ℕ} {x : ℝ} (h : Exceeds (t+1) n x)
    (ho : shortcut^[t] n%2 = 1) : Exceeds t n (child x 1) := by
  have hv : 2*shortcut (shortcut^[t] n) = 3*shortcut^[t] n+1 := by
    simp [shortcut,ho]; omega
  have hv' : 2*(shortcut (shortcut^[t] n):ℝ) = 3*(shortcut^[t] n:ℝ)+1 := by exact_mod_cast hv
  unfold Exceeds at h ⊢
  rw [count_succ,ho,pow_succ,pow_succ,iterate_succ_apply'] at h
  unfold child
  rw [pow_one]
  linarith only [h,congrArg (fun v => (2:ℝ)^t*v) hv']

theorem large_of_path {a t n : ℕ} {x : ℝ} (h : Exceeds t n x) (hq : oddInputs t n ≤ a) :
    Large a x (shortcut^[t] n) := by
  induction t generalizing a x with
  | zero =>
    simp only [Exceeds,oddInputs,pow_zero,one_mul,iterate_zero_apply] at h
    exact .nil (by linarith)
  | succ t ih =>
    rw [iterate_succ_apply']
    rw [count_succ] at hq
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] n) with ho|ho
    · have hv : 2*shortcut (shortcut^[t] n) = shortcut^[t] n := by
        simp [shortcut,ho]; omega
      apply Large.halve
      rw [hv]
      apply ih _ (by omega)
      have hv' : 2*(shortcut (shortcut^[t] n):ℝ) = (shortcut^[t] n:ℝ) := by exact_mod_cast hv
      unfold Exceeds at h ⊢
      rw [count_succ,ho,Nat.add_zero,pow_succ,iterate_succ_apply'] at h
      linarith only [h,congrArg (fun v => (2:ℝ)^t*v) hv']
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      have hv : 2*shortcut (shortcut^[t] n) = 3*shortcut^[t] n+1 := by
        simp [shortcut,ho]; omega
      exact .step (e:=1) (by decide) (by rw [pow_one,hv]) (ih (undo_odd h ho) (by omega))

private theorem last_odd {a k n : ℕ} (ha : 0 < a) (hk : a ≤ oddInputs k n) :
    ∃ t : ℕ, t < k ∧ oddInputs (t+1) n = a ∧ shortcut^[t] n%2 = 1 := by
  induction k with
  | zero => rw [oddInputs] at hk; omega
  | succ k ih =>
    by_cases h : a ≤ oddInputs k n
    · obtain ⟨t,ht,hq,ho⟩ := ih h
      exact ⟨t,by omega,hq,ho⟩
    rw [count_succ] at hk
    exact ⟨k,by omega,by rw [count_succ]; omega,by omega⟩

private theorem below {j y q : ℕ} (h : y ≤ 3^q*2^j) :
    shortcut^[j] y ≤ 3^(q+oddInputs j y) := by
  induction j generalizing y q with
  | zero => simpa [oddInputs] using h
  | succ j ih =>
    rw [iterate_succ_apply,oddInputs,Nat.add_comm (oddInputs j _),← Nat.add_assoc]
    apply ih
    rw [pow_succ, ← mul_assoc] at h
    rcases Nat.mod_two_eq_zero_or_one y with ho|ho
    · simp only [shortcut,ho,ite_true,Nat.add_zero]
      omega
    · rw [ho,pow_succ,mul_right_comm]
      unfold shortcut
      rw [ite_eq_right (show y%2 ≠ 0 by omega)]
      omega

private theorem undo_low {a t j n x : ℕ} (ha : oddInputs t n = a)
    (hy : shortcut^[t] n = x+2^j) (hl : 3^a*n < 2^(t+j)) :
    Exceeds t n x := by
  unfold Exceeds
  rw [ha,hy]
  rw [pow_add] at hl
  push_cast
  have h : (3:ℝ)^a*n < 2^t*2^j := by exact_mod_cast hl
  linarith only [h]

/-- All successful roots lie in this single set modulo 3^(A+1),
including when the actual cut depth is smaller. -/
noncomputable def test (A x : ℕ) :=
  if x%3 = 2 then ∅ else project A 1 (roots A (child x 1))

theorem necessary {a k u w A : ℕ} (ha : 0 < a) (hA : a ≤ A+1)
    (hw : 0 < w) (hp : Observed a k u w) :
    ∃ x j : ℕ, 0 < x ∧ x < 2^(A+1) ∧ oddInputs j x = u ∧ shortcut^[j] x = w ∧
      (x+2^j)%3^(A+1) ∈ test A x := by
  obtain ⟨⟨n,hn,hl⟩,_⟩ := mem_shared.mp hp
  simp only [label,Prod.mk.injEq] at hl
  obtain ⟨t,ht,hq,ho⟩ := last_odd (k:=k) (n:=n) ha (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ k from ht)
  let y := shortcut^[t+1] n
  have hq' : oddInputs j y = u := by
    have hh := hl.2
    rw [oddInputs_add_steps,hq] at hh
    exact Nat.add_left_cancel hh
  have hh : shortcut^[j] y = 3^u+w := by
    dsimp only [y]
    rw [← iterate_add_apply, Nat.add_comm j]
    exact hl.1
  have hy : 2^j < y := by
    by_contra! h
    have := below (q:=0) (j:=j) (y:=y) (by simpa)
    rw [Nat.zero_add,hq',hh] at this
    omega
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le' hy.le
  have hx₀ : 0 < x := by omega
  have he := undo_low hq hx (lt_ternary_iff.mp hn)
  have ht' : Large (A+1) x y := large_of_path he (hq.le.trans hA)
  have hb : x < 2^(A+1) := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(A+1))
    have hu : (3:ℝ)^(A+1) ≤ 2^(A+1)*2^(A+1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith only [ht'.limit,hu,show (0:ℝ) < 2^(A+1) by positivity]
  have hy' : 2*y = 3*shortcut^[t] n+1 := by
    unfold y
    rw [iterate_succ_apply']
    simp [shortcut,ho]
    omega
  have hr : x%3 ≠ 2 := by
    intro hr
    have ht₂ : 2^j%3 = 0 := by omega
    have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ht₂)
    omega
  have hq₀ := hq
  rw [count_succ,ho] at hq₀
  have hz := large_of_path (undo_odd he ho) (show oddInputs t n ≤ A by omega)
  have hv : 2^1*(x+2^j) ≡ 3*shortcut^[t] n+1 [MOD 3^(A+1)] := by rw [← hx,pow_one,hy']
  rw [hx,← mul_one (2^j),oddInputs_lift] at hq'
  rw [hx,← mul_one (2^j),shortcut_lift,mul_one,hq'] at hh
  refine ⟨x,j,hx₀,hb,hq',by omega,?_⟩
  rw [test,ite_eq_right hr]
  exact project_mem hv hz

end Collatz.Cut.Tail
