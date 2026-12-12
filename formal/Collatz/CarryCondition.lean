import Collatz.CarryLaw

/-! # Refining finite conditional laws on their positive cells -/

namespace Collatz.Carry.Law
open Finset
noncomputable section

variable {Ω H B G : Type*} [Fintype Ω] [Fintype H] [Fintype B] [Fintype G]
variable (μ : Law Ω)

theorem mono_pos {f g : Ω → ℝ} (h : ∀ x, 0 < μ.p x → f x ≤ g x) :
    μ.expct f ≤ μ.expct g := by
  apply sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem eq_pos {f g : Ω → ℝ} (h : ∀ x, 0 < μ.p x → f x = g x) :
    μ.expct f = μ.expct g :=
  le_antisymm (μ.mono_pos fun x hx => (h x hx).le)
    (μ.mono_pos fun x hx => (h x hx).ge)

theorem expct_comm (ν : Law H) (f : Ω → H → ℝ) :
    μ.expct (fun x => ν.expct (f x)) = ν.expct (fun y => μ.expct fun x => f x y) := by
  simp only [expct, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eval_const {f : Ω → ℝ} {a : ℝ} (h : ∀ x, 0 < μ.p x → f x = a) :
    μ.expct f = a :=
  (μ.eq_pos (g := fun _ => a) h).trans (μ.const a)

theorem p_le_one (x : Ω) : μ.p x ≤ 1 :=
  (single_le_sum nonneg_fun (mem_univ x)).trans_eq μ.total
where
  nonneg_fun (z : Ω) (_ : z ∈ univ) : 0 ≤ μ.p z := μ.nonneg _

variable [DecidableEq H]

theorem push_pos (f : Ω → H) {x : Ω} (hx : 0 < μ.p x) :
    0 < (μ.push f).p (f x) := by
  have h0 (z : Ω) (_ : z ∈ univ) : 0 ≤ cell f (f x) μ.p z := by
    unfold cell
    split <;> [exact μ.nonneg _;exact le_rfl]
  have hp := single_le_sum h0 (mem_univ x)
  exact lt_of_lt_of_le (by simpa [cell] using hx) hp

theorem post_point (f : Ω → H) {u : H} (hu : 0 < (μ.push f).p u) (x : Ω) :
    (μ.post f u).p x = cell f u μ.p x / (μ.push f).p u := by
  simp only [post, hu.ne', ite_false]

theorem post_of_pos (f : Ω → H) {u : H} (hu : 0 < (μ.push f).p u)
    {x : Ω} (hx : 0 < (μ.post f u).p x) : f x = u ∧ 0 < μ.p x := by
  have h := mul_pos hu hx
  rw [disintegrate] at h
  unfold cell at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact False.elim ((lt_irrefl _) h)

theorem post_pos (f : Ω → H) {x : Ω} (hx : 0 < μ.p x) :
    0 < (μ.post f (f x)).p x := by
  have h := μ.push_pos f hx
  simp only [post_point μ f h, cell, ite_true]
  exact div_pos hx h

theorem push_support (f : Ω → H) {u : H} (hu : 0 < (μ.push f).p u) :
    ∃ x, f x = u ∧ 0 < μ.p x := by
  by_contra! h
  have hzero : (μ.push f).p u = 0 := by
    refine sum_eq_zero (fun x _ => ?_)
    unfold cell
    split
    · exact le_antisymm (h x (by assumption)) (μ.nonneg _)
    · rfl
  exact hu.ne hzero.symm

theorem expct_post (f : Ω → H) (g : Ω → ℝ) :
    μ.expct (fun x => (μ.post f (f x)).expct g) = μ.expct g := by
  rw [← μ.expct_push f (fun u => (μ.post f u).expct g)]
  exact μ.tower f (fun _ => g)

theorem post_congr (f : Ω → H) [DecidableEq B] (g : Ω → B)
    {u : H} {v : B} (h : ∀ x, 0 < μ.p x → (f x = u ↔ g x = v)) :
    μ.post f u = μ.post g v := by
  have he : cell f u μ.p = cell g v μ.p := by
    ext x
    rcases (μ.nonneg x).eq_or_lt with h₀ | h₁
    · simp [cell, ← h₀]
    · simp [cell, h x h₁]
  have hm : (μ.push f).p u = (μ.push g).p v := by simp only [push, he]
  simp only [post, he, hm]

@[ext] theorem ext {ν μ' : Law Ω} (h : ∀ x, ν.p x = μ'.p x) : ν = μ' := by
  cases ν
  cases μ'
  congr
  exact funext h

variable [DecidableEq B]

theorem post_refine (f : Ω → H) (g : Ω → B)
    {u : H} {v : B} (h : ∀ x, 0 < μ.p x → g x = v → f x = u)
    (hv : 0 < (μ.push g).p v) :
    (μ.post f u).post g v = μ.post g v := by
  have hm (x : Ω) : (μ.push f).p u * cell g v (μ.post f u).p x = cell g v μ.p x := by
    unfold cell
    split
    · rename_i hx
      rw [μ.disintegrate]
      rcases (μ.nonneg x).eq_or_lt with h₀ | h₁
      · simp [cell, ← h₀]
      · simp [cell, h x h₁ hx]
    · simp
  have hsum : (μ.push f).p u * ((μ.post f u).push g).p v = (μ.push g).p v := by
    change (μ.push f).p u * ∑ x, cell g v (μ.post f u).p x = ∑ x, cell g v μ.p x
    rw [mul_sum]
    exact sum_congr rfl fun x _ => hm x
  apply ext
  intro x
  apply mul_left_cancel₀ hv.ne'
  rw [μ.disintegrate g, ← hsum, mul_assoc, (μ.post f u).disintegrate g, hm]

/-- A digit score averaged over the indicated information. -/
def cost (f : Ω → H) (X : Ω → B) (Φ : (B → ℝ) → ℝ) :=
  μ.expct fun x => Φ (μ.posterior f X (f x)).p

theorem cost_refine [DecidableEq G] (f : Ω → H) (g : Ω → B) (X : Ω → G)
    (Φ : (G → ℝ) → ℝ)
    (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → g x = g y → f x = f y) :
    μ.cost g X Φ =
      (μ.push f).expct (fun u => (μ.post f u).cost g X Φ) := by
  unfold cost posterior
  rw [← μ.tower f (fun _ x => Φ (((μ.post g (g x)).push X).p))]
  apply eq_pos
  intro u hu
  apply eq_pos
  intro x hx
  obtain ⟨hxu,hx'⟩ := μ.post_of_pos f hu hx
  rw [μ.post_refine f g (fun y hy he => (h y x hy hx' he).trans hxu)
    (μ.push_pos g hx')]

theorem cost_congr [DecidableEq G] (f : Ω → H) (g : Ω → B) (X : Ω → G)
    (Φ : (G → ℝ) → ℝ)
    (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → (f x = f y ↔ g x = g y)) :
    μ.cost f X Φ = μ.cost g X Φ := by
  unfold cost posterior
  exact μ.eq_pos fun x hx => by
    rw [μ.post_congr f g (fun y hy => h y x hy hx)]

theorem cost_eq (f : Ω → H) (X : Ω → B) (Φ : (B → ℝ) → ℝ) :
    μ.cost f X Φ = (μ.push f).expct (fun u => Φ (μ.posterior f X u).p) :=
  (μ.expct_push f (fun u => Φ (μ.posterior f X u).p)).symm

theorem cost_trivial (f : Ω → H) (X : Ω → B) (Φ : (B → ℝ) → ℝ)
    (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → f x = f y) :
    μ.cost f X Φ = Φ (μ.push X).p := by
  apply μ.eval_const
  intro x hx
  have he : (μ.push f).p (f x) = 1 := by
    refine Eq.trans ?_ μ.total
    apply sum_congr rfl
    intro y _
    rcases (μ.nonneg y).eq_or_lt with hy | hy
    · simp [cell, ← hy]
    · simp [cell, h y x hy hx]
  have hp : μ.post f (f x) = μ := by
    apply ext
    intro y
    have hz := μ.disintegrate f (f x) y
    rw [he, one_mul] at hz
    rw [hz]
    rcases (μ.nonneg y).eq_or_lt with hy | hy
    · simp [cell, ← hy]
    · simp [cell, h y x hy hx]
  unfold posterior
  rw [hp]

/-- Each reference probability vector admits a supporting linear test. -/
def Supports (Φ : (B → ℝ) → ℝ) : Prop :=
  ∀ π : Law B, ∃ g : B → ℝ, π.expct g = Φ π.p ∧
    ∀ ν : Law B, ν.expct g ≤ Φ ν.p

theorem witness (f : Ω → H) (X : Ω → B) (Φ : (B → ℝ) → ℝ) (hs : Supports Φ) :
    ∃ g : H → B → ℝ, μ.cost f X Φ = μ.expct (fun x => g (f x) (X x)) ∧
       ∀ u (ν : Law B), ν.expct (g u) ≤ Φ ν.p := by
  choose g hg hu using fun u => hs (μ.posterior f X u)
  refine ⟨g,?_,hu⟩
  rw [cost_eq, ← μ.tower f (fun u x => g u (X x))]
  apply eq_pos
  intro u _
  rw [← hg u]
  exact (μ.post f u).expct_push X (g u)

end
end Collatz.Carry.Law
