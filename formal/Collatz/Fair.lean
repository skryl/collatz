import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite fair binary trees
-/

namespace Collatz

variable {S : Type*}

/-- Average a terminal function over all paths of the given length. -/
noncomputable def fair (T : S → Bool → S) : ℕ → (S → ℝ) → S → ℝ
  | 0, f, s => f s
  | n+1, f, s => (fair T n f (T s false) + fair T n f (T s true)) / 2

variable (T : S → Bool → S)

@[simp] theorem fair_zero (f : S → ℝ) (s : S) : fair T 0 f s = f s := rfl

theorem fair_succ (n : ℕ) (f : S → ℝ) (s : S) :
    fair T (n + 1) f s = (fair T n f (T s false) + fair T n f (T s true)) / 2 := rfl

theorem fair_add (m n : ℕ) (f : S → ℝ) (s : S) :
    fair T (m + n) f s = fair T m (fair T n f) s := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => simp only [Nat.succ_add, fair_succ, ih]

@[simp] theorem fair_const (n : ℕ) (a : ℝ) (s : S) :
    fair T n (fun _ => a) s = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [fair_succ, ih, ih]; ring

theorem fair_mono (n : ℕ) {f g : S → ℝ} (h : ∀ x, f x ≤ g x) (s : S) :
    fair T n f s ≤ fair T n g s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    rw [fair_succ, fair_succ]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem fair_le (n : ℕ) {f : S → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) (s : S) :
    fair T n f s ≤ a :=
  (fair_mono T n (g := fun _ => a) h s).trans_eq (fair_const T n a s)

theorem le_fair (n : ℕ) {f : S → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) (s : S) :
    a ≤ fair T n f s :=
  (fair_const T n a s).symm.trans_le (fair_mono T n (f := fun _ => a) h s)

theorem fair_nonneg (n : ℕ) {f : S → ℝ} (h : ∀ x, 0 ≤ f x) (s : S) :
    0 ≤ fair T n f s :=
  le_fair T n h s

theorem fair_add_fun (n : ℕ) (f g : S → ℝ) (s : S) :
    fair T n (fun x => f x + g x) s = fair T n f s + fair T n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [fair_succ, fair_succ, fair_succ, ih, ih]; ring

theorem fair_sub_fun (n : ℕ) (f g : S → ℝ) (s : S) :
    fair T n (fun x => f x - g x) s = fair T n f s - fair T n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [fair_succ, fair_succ, fair_succ, ih, ih]; ring

theorem fair_mul_left (n : ℕ) (a : ℝ) (f : S → ℝ) (s : S) :
    fair T n (fun x => a * f x) s = a * fair T n f s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [fair_succ, fair_succ, ih, ih]; ring

theorem fair_sum {ι : Type*} (n : ℕ) (I : Finset ι) (f : ι → S → ℝ) (s : S) :
    fair T n (fun x => ∑ i ∈ I, f i x) s = ∑ i ∈ I, fair T n (f i) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I h ih =>
    simp only [Finset.sum_insert h]
    rw [fair_add_fun, ih]

/-- Evaluate the last step inside the average over the first n steps. -/
theorem fair_last (n : ℕ) (f : S → ℝ) (s : S) :
    fair T (n + 1) f s = fair T n (fun x => (f (T x false) + f (T x true)) / 2) s :=
  fair_add T n 1 f s

theorem fair_drift (n : ℕ) {f : S → ℝ} {a : ℝ}
    (h : ∀ x, (f (T x false) + f (T x true)) / 2 ≤ f x + a) (s : S) :
    fair T n f s ≤ f s + n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fair_last]
    apply (fair_mono T n h s).trans
    rw [fair_add_fun, fair_const, Nat.cast_succ]
    linarith

theorem fair_contraction (n : ℕ) {f : S → ℝ} {r B : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, (f (T x false) + f (T x true)) / 2 ≤ r * f x + (1 - r) * B)
    (s : S) : fair T n f s ≤ r ^ n * f s + (1 - r ^ n) * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fair_last]
    apply (fair_mono T n h s).trans
    rw [fair_add_fun, fair_const, fair_mul_left, pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih hr]

end Collatz
