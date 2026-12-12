import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Continuation value of finite digit windows

Use total variation for the one-digit bias and work with unnormalized
weights. The value is homogeneous, convex and bounded by total mass.
-/

namespace Collatz.Carry

open Finset
noncomputable section

variable {G B : Type*} [Fintype G] [Fintype B] [DecidableEq B]

def cell (f : G → B) (u : B) (p : G → ℝ) (x : G) :=
  if f x = u then p x else 0

def bias (f : G → B) (p : G → ℝ) :=
  (∑ u, |(∑ x, cell f u p x) - (∑ x, p x) / (Fintype.card B:ℝ)|) / 2

def value (d : ℕ → G → B) : ℕ → ℕ → (G → ℝ) → ℝ
  | 0, _, _ => 0
  | k+1, g, p =>
    max (bias (d g) p) (∑ u, value d k (g+1) (cell (d g) u p))

theorem cell_sum_abs (f : G → B) (p : G → ℝ) :
    ∑ u, ∑ x, |cell f u p x| = ∑ x, |p x| := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (f x)]
  · simp [cell]
  · intro u _ hu
    simp [cell, Ne.symm hu]
  · simp

theorem bias_nonneg (f : G → B) (p : G → ℝ) : 0 ≤ bias f p := by
  unfold bias
  exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem bias_norm [Nonempty B] (f : G → B) (p : G → ℝ) :
    bias f p ≤ ∑ x, |p x| := by
  have hc : 0 < (Fintype.card B:ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  let m := (∑ x, p x) / (Fintype.card B:ℝ)
  have hsum : ∑ _u : B, |m| = |∑ x, p x| := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold m
    rw [abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
  calc
    _ ≤ ∑ u, ((∑ x, |cell f u p x|) + |m|) := by
      refine sum_le_sum fun u _ =>
        (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, cell_sum_abs, hsum]
      linarith only [abs_sum_le_sum_abs p univ]

theorem value_bound [Nonempty B] (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ) :
    value d k g p ∈ Set.Icc (0:ℝ) (∑ x, |p x|) := by
  induction k generalizing g p with
  | zero =>
    rw [value]
    exact ⟨le_rfl, sum_nonneg fun _ _ => abs_nonneg _⟩
  | succ k ih =>
    rw [value]
    refine ⟨le_max_of_le_left (bias_nonneg _ _), max_le (bias_norm _ _) ?_⟩
    exact (sum_le_sum fun _ _ => (ih _ _).2).trans_eq (cell_sum_abs _ _)

theorem value_mono (d : ℕ → G → B) {k k' : ℕ} (hk : k ≤ k') (g : ℕ) (p : G → ℝ) :
    value d k g p ≤ value d k' g p := by
  induction k generalizing k' g p with
  | zero =>
    cases k' with
    | zero => exact le_rfl
    | succ k' => rw [value, value]; exact le_max_of_le_left (bias_nonneg _ _)
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ k' =>
      rw [value, value]
      exact max_le_max le_rfl (sum_le_sum fun _ _ => ih (by omega) _ _)

omit [Fintype G] [Fintype B] in
theorem cell_add (f : G → B) (u : B) (p r : G → ℝ) :
    cell f u (p+r) = cell f u p + cell f u r := by
  ext x
  simp only [cell, Pi.add_apply]
  split <;> simp

omit [Fintype G] [Fintype B] in
theorem cell_scale (f : G → B) (u : B) (p : G → ℝ) (a : ℝ) :
    cell f u (fun x => a * p x) = fun x => a * cell f u p x := by
  ext x
  simp only [cell]
  split <;> simp

theorem bias_add_le (f : G → B) (p r : G → ℝ) :
    bias f (p+r) ≤ bias f p + bias f r := by
  unfold bias
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun u _ => ?_
  simp only [cell_add, Pi.add_apply, sum_add_distrib, add_div]
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem bias_scale (f : G → B) (p : G → ℝ) (a : ℝ) :
    bias f (fun x => a * p x) = |a| * bias f p := by
  unfold bias
  simp only [cell_scale, ← mul_sum, mul_div_assoc]
  rw [← mul_div_assoc |a|, mul_sum _ _ |a|]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sub, abs_mul]

theorem value_add_le (d : ℕ → G → B) (k g : ℕ) (p r : G → ℝ) :
    value d k g (p+r) ≤ value d k g p + value d k g r := by
  induction k generalizing g p r with
  | zero => simp [value]
  | succ k ih =>
    rw [value, value, value]
    apply max_le
    · exact (bias_add_le _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [cell_add]
    exact ih _ _ _

theorem value_scale (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ) (a : ℝ) :
    value d k g (fun x => a * p x) = |a| * value d k g p := by
  induction k generalizing g p with
  | zero => simp [value]
  | succ k ih =>
    rw [value, value, bias_scale, mul_max_of_nonneg _ _ (abs_nonneg a), mul_sum]
    simp only [cell_scale, ih]

theorem value_diff [Nonempty B] (d : ℕ → G → B) (k g : ℕ) (p r : G → ℝ) :
    value d k g p ≤ ∑ x, |p x - r x| + value d k g r := by
  have h := value_add_le d k g (p-r) r
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (value_bound _ _ _ _).2 le_rfl)

theorem value_sum_le {ι : Type*} (d : ℕ → G → B) (k g : ℕ)
    (S : Finset ι) (p : ι → G → ℝ) :
    value d k g (∑ i ∈ S, p i) ≤ ∑ i ∈ S, value d k g (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := value_scale d k g 0 0
    simp only [sum_empty]
    change value d k g (fun _ => 0) ≤ _
    simpa using h.le
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (value_add_le _ _ _ _ _).trans (add_le_add le_rfl ih)

theorem value_mix_le {ι : Type*} (d : ℕ → G → B) (k g : ℕ)
    (S : Finset ι) (p : ι → G → ℝ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    value d k g (fun x => ∑ i ∈ S, a i * p i x) ≤
      ∑ i ∈ S, a i * value d k g (p i) := by
  have h := value_sum_le d k g S (fun i x => a i * p i x)
  rw [← show (∑ i ∈ S, fun x => a i * p i x) = fun x => ∑ i ∈ S, a i * p i x from
    by ext; simp only [Finset.sum_apply]]
  exact h.trans_eq (sum_congr rfl fun i _ => by rw [value_scale, abs_of_nonneg (ha i)])

variable {H : Type*} [Fintype H]

theorem bias_reindex (φ : H ≃ G) (f : G → B) (p : G → ℝ) :
    bias (fun y => f (φ y)) (fun y => p (φ y)) = bias f p := by
  unfold bias
  rw [φ.sum_comp p]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← φ.sum_comp (cell f u p)]
  rfl

theorem value_reindex (φ : H ≃ G) (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ) :
    value (fun i y => d i (φ y)) k g (fun y => p (φ y)) = value d k g p := by
  induction k generalizing g p with
  | zero => rfl
  | succ k ih =>
    rw [value, value, bias_reindex]
    exact congrArg (max _) (sum_congr rfl fun u _ => ih (g+1) (cell (d g) u p))

omit [Fintype G] [Fintype B] in
theorem cell_perm {f f' : G → B} {p : G → ℝ} {σ : Equiv.Perm B}
    (h : ∀ x, p x ≠ 0 → f' x = σ (f x)) (u : B) : cell f' (σ u) p = cell f u p := by
  ext x
  by_cases hx : p x = 0
  · simp [cell, hx]
  · simp [cell, h x hx]

theorem bias_perm {f f' : G → B} {p : G → ℝ} {σ : Equiv.Perm B}
    (h : ∀ x, p x ≠ 0 → f' x = σ (f x)) : bias f p = bias f' p := by
  unfold bias
  congr 1
  apply Fintype.sum_equiv σ
  intro u
  rw [cell_perm h]

/-- The new digit at each step is obtained from the previous coding by a
permutation allowed to depend on its lower digits. -/
def Compatible (d d' : ℕ → G → B) (k g : ℕ) (p : G → ℝ) : Prop :=
  ∀ i < k, ∀ w : ℕ → B, ∃ σ : Equiv.Perm B, ∀ x, p x ≠ 0 →
    (∀ j < i, d (g+j) x = w j) → d' (g+i) x = σ (d (g+i) x)

theorem value_perm [Nonempty B] {d d' : ℕ → G → B} {k g : ℕ} {p : G → ℝ}
    (h : Compatible d d' k g p) : value d k g p = value d' k g p := by
  induction k generalizing g p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨σ,hσ⟩ := h 0 (Nat.succ_pos k) (fun _ => b)
    have ht (x : G) (hx : p x ≠ 0) : d' g x = σ (d g x) :=
      hσ x hx (fun _ hlt => False.elim (Nat.not_lt_zero _ hlt))
    rw [value, value, bias_perm ht]
    congr 1
    apply Fintype.sum_equiv σ
    intro u
    rw [cell_perm ht]
    apply ih
    intro i hi w
    let w' : ℕ → B
      | 0 => u
      | n+1 => w n
    obtain ⟨τ,hτ⟩ := h (i+1) (by omega) w'
    refine ⟨τ, ?_⟩
    intro x hx hpref
    have hd : d g x = u := by by_contra hne; exact hx (by simp [cell, hne])
    have hx' : p x ≠ 0 := fun hz => hx (by simp [cell,hz])
    rw [show g+1+i = g+(i+1) by omega]
    apply hτ x hx'
    intro j hj
    cases j with
    | zero => exact hd
    | succ j =>
      rw [show g+j.succ = g+1+j by omega]
      exact hpref j (by omega)

/-- The unnormalized expected value after observing the next digit. -/
def later (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ) :=
  ∑ u, value d k (g+1) (cell (d g) u p)

theorem later_le (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ) :
    later d k g p ≤ value d (k+1) g p := by
  rw [value]
  exact le_max_right _ _

/-- All equal-mass fibers give zero total variation. -/
theorem bias_zero [Nonempty B] (f : G → B) (p : G → ℝ)
    (h : ∀ a b : B, ∃ φ : Equiv.Perm G, ∀ x, p (φ x) = p x ∧
      (f (φ x) = b ↔ f x = a)) :
    bias f p = 0 := by
  have hc : 0 < (Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  have he (a b : B) : ∑ x, cell f a p x = ∑ x, cell f b p x := by
    obtain ⟨φ,hφ⟩ := h a b
    apply Fintype.sum_equiv φ
    intro x
    simp [cell, (hφ x).1, (hφ x).2]
  have ha (a : B) : ∑ x, cell f a p x = (∑ x, p x) / (Fintype.card B:ℝ) := by
    apply (eq_div_iff hc.ne').mpr
    rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    calc
      _ = ∑ b, ∑ x, cell f b p x := sum_congr rfl fun b _ => he a b
      _ = _ := by rw [sum_comm]; simp [cell]
  simp [bias, ha]

/-- Permutations that fix preceding digits and act transitively at each
new digit imply uniform conditional digits throughout the window. -/
theorem value_zero [Nonempty B] (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ)
    (hs : ∀ i, g ≤ i → i < g+k → ∀ a b : B, ∃ φ : Equiv.Perm G,
       ∀ x, p (φ x) = p x ∧ (∀ j < i, d j (φ x) = d j x) ∧
                    (d i (φ x) = b ↔ d i x = a)) :
    value d k g p = 0 := by
  induction k generalizing g p with
  | zero => rfl
  | succ k ih =>
    have hb : bias (d g) p = 0 := by
      apply bias_zero
      intro a b
      obtain ⟨φ,hφ⟩ := hs g le_rfl (by omega) a b
      exact ⟨φ, fun x => ⟨(hφ x).1, (hφ x).2.2⟩⟩
    rw [value, hb, sum_eq_zero]
    · simp
    intro u _
    apply ih
    intro i hi hi' a b
    obtain ⟨φ,hφ⟩ := hs i (by omega) (by omega) a b
    refine ⟨φ, fun x => ⟨?_, (hφ x).2⟩⟩
    simp only [cell, (hφ x).1, (hφ x).2.1 g hi]

/-- Above the current low digit, any representative law invariant under
the indicated permutations has zero continuation value. -/
theorem later_osc [Nonempty B] (d : ℕ → G → B) (k : ℕ) (p : G → ℝ)
    (r : G → G) (hr : ∀ x y, d 0 x = d 0 y → r x = r y)
    (hs : ∀ i, 1 ≤ i → i < 1+k → ∀ a b : B, ∃ φ : Equiv.Perm G,
       ∀ x, (∀ j < i, d j (φ x) = d j x) ∧
                    (d i (φ x) = b ↔ d i x = a)) :
    later d k 0 p ≤ ∑ x, |p x - p (r x)| := by
  have hz (u : B) : value d k 1 (cell (d 0) u (fun x => p (r x))) = 0 := by
    apply value_zero
    intro i hi hi' a b
    obtain ⟨φ,hφ⟩ := hs i hi hi' a b
    refine ⟨φ, fun x => ⟨?_, hφ x⟩⟩
    have ht := (hφ x).1 0 hi
    simp only [cell, ht, hr _ _ ht]
  have hu (u : B) : value d k 1 (cell (d 0) u p) ≤
      ∑ x, |cell (d 0) u (fun y => p y - p (r y)) x| := by
    have h := value_diff d k 1 (cell (d 0) u p) (cell (d 0) u (fun x => p (r x)))
    rw [hz, add_zero] at h
    refine h.trans_eq (sum_congr rfl fun x _ => ?_)
    unfold cell
    split <;> simp
  exact (sum_le_sum fun u _ => hu u).trans_eq (cell_sum_abs _ _)

end
end Collatz.Carry
