import Collatz.CarryPart
import Collatz.CarryCondition
import Collatz.CarryModel

/-! # From conditional window scores to numerical table entries -/

namespace Collatz.Carry

open Finset
noncomputable section

variable {Ω H G B : Type*} [Fintype Ω] [Fintype H] [Fintype G] [Fintype B]
    [DecidableEq G] [DecidableEq H] [DecidableEq B]

private def massMap (f : Ω → G) (p : Ω → ℝ) (u : G) :=
  ∑ x, cell f u p x

omit [Fintype G] [Fintype B] in
private theorem mass_cell (f : Ω → G) (p : Ω → ℝ) (d : G → B) (u : B) :
    cell d u (massMap f p) = massMap f (cell (fun x => d (f x)) u p) := by
  ext y
  unfold massMap cell
  simp only [ite_sum_zero]
  exact sum_congr rfl fun z _ => by by_cases h : f z = y <;> simp [h]

private theorem mass_bias (f : Ω → G) (p : Ω → ℝ) (d : G → B) :
    bias d (massMap f p) = bias (fun x => d (f x)) p := by
  have he (a : Ω → ℝ) : (∑ y, massMap f a y) = ∑ x, a x := by
    unfold massMap
    rw [sum_comm]
    simp [cell]
  simp only [bias, mass_cell, he]

private theorem mass_value (f : Ω → G) (d : ℕ → G → B) (d' : ℕ → Ω → B)
    (p : Ω → ℝ) (k g g' : ℕ) (h : ∀ i < k, ∀ x, d (g+i) (f x) = d' (g'+i) x) :
    value d k g (massMap f p) = value d' k g' p := by
  induction k generalizing g g' p with
  | zero => rfl
  | succ k ih =>
    have hd : (fun x => d g (f x)) = d' g' := funext (h 0 (Nat.succ_pos _))
    rw [value, value, mass_bias, hd]
    congr 1
    apply sum_congr rfl
    intro b _
    rw [mass_cell, hd]
    apply ih
    intro i hi x
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h (i+1) (by omega) x

namespace Law

variable (μ : Law Ω) (f : Ω → H) (z : Ω → ℤ) {q : ℕ} [NeZero q]

def digits (q : ℕ) (z : Ω → ℤ) (j : ℕ) (x : Ω) := symbol q j (z x)

def upper (q g k : ℕ) (z : Ω → ℤ) (x : Ω) := part q g k (z x)

theorem block_value (q : ℕ) [NeZero q] (g k : ℕ) :
    value (digit q) k 0 (μ.push (upper q g k z)).p = value (digits q z) k g μ.p := by
  exact mass_value (upper q g k z) (digit q) (digits q z) μ.p k 0 g
    (fun i hi x => by simpa only [Nat.zero_add, upper, digits] using digit_part (g := g) (q := q) (z x) hi)

theorem block_later (q : ℕ) [NeZero q] (g k : ℕ) :
    later (digit q) k 0 (μ.push (upper q g (k+1) z)).p =
    later (digits q z) k g μ.p := by
  have hd : (fun x => digit q 0 (upper q g (k+1) z x)) = digits q z g :=
    funext fun x => digit_part (g := g) (z x) (Nat.succ_pos k)
  apply sum_congr rfl
  intro b _
  change value _ k _ (cell _ _ (massMap (upper q g (k+1) z) μ.p)) = _
  rw [mass_cell, hd]
  apply mass_value
  intro i hi x
  simpa only [Nat.zero_add, Nat.add_assoc, upper, digits] using
    digit_part (g := g) (k := k+1) (q := q) (z x) (show 1+i < k+1 by omega)

theorem post_later (d : ℕ → Ω → B) (g k : ℕ) :
    (μ.push (d g)).expct (fun a => value d k (g+1) (μ.post (d g) a).p) =
       later d k g μ.p := by
  apply sum_congr rfl
  intro a _
  have hh : cell (d g) a μ.p = fun x => (μ.push (d g)).p a * (μ.post (d g) a).p x :=
    funext fun x => (disintegrate μ _ a x).symm
  rw [hh,value_scale, abs_of_nonneg ((μ.push (d g)).nonneg _)]

def raw (d : ℕ → Ω → B) (k g : ℕ) :=
  μ.expct fun x => value d k g (μ.post f (f x)).p

theorem raw_eq (q : ℕ) [NeZero q] (g k : ℕ) :
    μ.raw f (digits q z) k g =
      μ.cost f (upper q g k z) (value (digit q) k 0) := by
  unfold raw cost posterior
  simp only [block_value]

theorem raw_succ (d : ℕ → Ω → G) (k g : ℕ) (f' : Ω → B)
    (hobs : ∀ x y, 0 < μ.p x → 0 < μ.p y →
      (f' x = f' y ↔ f x = f y ∧ d g x = d g y)) :
    μ.raw f' d k (g+1) = (μ.push f).expct (fun u => later d k g (μ.post f u).p) := by
  unfold raw
  rw [← μ.tower f (fun _ x => value d k (g+1) (μ.post f' (f' x)).p)]
  apply eq_pos
  intro u hu
  rw [← post_later, expct_push]
  apply eq_pos
  intro x hx
  obtain ⟨hxu,hx'⟩ := μ.post_of_pos f hu hx
  have hh : (μ.post f u).post f' (f' x) = μ.post f' (f' x) :=
    μ.post_refine f f' (fun y hy he => ((hobs y x hy hx').mp he).1.trans hxu)
      (μ.push_pos f' hx')
  rw [← hh, (μ.post f u).post_congr f' (d g) (v := d g x) (u := f' x) ?_]
  intro y hy
  obtain ⟨hyu,hy'⟩ := μ.post_of_pos f hu hy
  simp only [hobs y x hy' hx', hyu, hxu, true_and]

theorem raw_shift (d : ℕ → Ω → G) (k g : ℕ) (f' : Ω → B)
    (hobs : ∀ x y, 0 < μ.p x → 0 < μ.p y →
      (f' x = f' y ↔ f x = f y ∧ d g x = d g y)) :
    μ.raw f' d k (g+1) ≤ μ.raw f d (k+1) g := by
  rw [raw_succ μ f d _ _ f' hobs, expct_push]
  exact μ.mono (fun x => later_le _ _ _ _)

end Law

namespace Stage

variable (t : Stage)

def obsLow (q g : ℕ) (x : t.Ω) := (t.obs x, t.low q g x)

def V (q : ℕ) [NeZero q] (g k : ℕ) :=
  t.law.raw (t.obsLow q g) (Law.digits q t.z) k g

def E (q : ℕ) [NeZero q] (g k : ℕ) :=
  t.law.cost (t.obsLow q g) (Law.upper q g k t.z) sqMass

theorem obsLow_mono {q g k : ℕ} {x y : t.Ω}
    (h : t.obsLow q k x = t.obsLow q k y) (hg : g ≤ k) :
    t.obsLow q g x = t.obsLow q g y := by
  simp only [obsLow, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, lo_mono h.2 hg⟩

theorem obsLow_succ (q g : ℕ) [NeZero q] (x y : t.Ω) :
    t.obsLow q (g+1) x = t.obsLow q (g+1) y ↔
      t.obsLow q g x = t.obsLow q g y ∧
        Law.digits q t.z g x = Law.digits q t.z g y := by
  change ((t.obs x, lo q (g+1) (t.z x)) = (t.obs y, lo q (g+1) (t.z y))) ↔
    ((t.obs x, lo q g (t.z x)) = (t.obs y, lo q g (t.z y))) ∧
      symbol q g (t.z x) = symbol q g (t.z y)
  simp only [Prod.mk.injEq, lo_succ, and_assoc]

variable (q : ℕ) [NeZero q]

theorem V_cost (g k : ℕ) : t.V q g k =
    t.law.cost (t.obsLow q g) (Law.upper q g k t.z) (value (digit q) k 0) :=
  t.law.raw_eq _ _ _ _ _

theorem V_extend (g k : ℕ) : t.V q g k ≤ t.V q 0 (g+k) := by
  induction g generalizing k with
  | zero => simp
  | succ g ih =>
    have h : t.V q (g+1) k ≤ t.V q g (k+1) :=
      t.law.raw_shift _ _ _ _ _ (fun x y _ _ => t.obsLow_succ q g x y)
    rw [show g.succ+k = g+(k+1) by omega]
    exact h.trans (ih _)

theorem V_mono (g : ℕ) : Monotone (t.V q g) :=
  fun _ _ hk => t.law.mono fun _ => value_mono _ hk _ _

theorem V_bound (g k : ℕ) : t.V q g k ∈ Set.Icc (0 : ℝ) 1 := by
  apply t.law.bounded
  intro x
  let ν := t.law.post (t.obsLow q g) (t.obsLow q g x)
  have hu := value_bound (Law.digits q t.z) k g ν.p
  simp only [abs_of_nonneg (ν.nonneg _), ν.total] at hu
  exact hu

theorem E_bound (g k : ℕ) : t.E q g k ∈ Set.Icc (0 : ℝ) 1 := by
  apply t.law.bounded
  intro x
  let ν := t.law.posterior (t.obsLow q g) (Law.upper q g k t.z) (t.obsLow q g x)
  change sqMass ν.p ∈ Set.Icc (0:ℝ) 1
  refine ⟨sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  rw [← ν.total]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_of_le_one_right (ν.nonneg i) (ν.p_le_one i)

theorem V_first : t.V q 0 1 = first q t := by
  unfold V first Law.raw
  rw [Law.expct_push]
  apply Law.eq_pos
  intro x _
  have h : t.law.post (t.obsLow q 0) (t.obsLow q 0 x) = t.law.post t.obs (t.obs x) := by
    apply Law.post_congr
    intro y _
    simp only [obsLow, Prod.mk.injEq]
    have hz : t.low q 0 y = t.low q 0 x := lo_iff.mpr (by simp)
    simp only [hz, and_true]
  rw [h, value]
  simp only [value, sum_const_zero, max_eq_left (bias_nonneg _ _)]
  congr 1
  funext y
  simp only [Law.digits, symbol, pow_zero, Int.ediv_one]

theorem V_later (g k : ℕ) :
    t.V q (g+1) k =
      (t.law.push (t.obsLow q g)).expct fun u =>
        later (digit q) k 0 (t.law.posterior (t.obsLow q g)
          (Law.upper q g (k+1) t.z) u).p := by
  unfold V Law.posterior
  rw [Law.raw_succ _ (t.obsLow q g) _ _ _ _ (fun x y _ _ => t.obsLow_succ q g x y)]
  simp only [Law.block_later]

end Stage
end
end Collatz.Carry
