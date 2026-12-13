import Collatz.Locality

/-!
# Finite returns and escape

A fixed time horizon admits only boundedly many starting values with
a repeated vertex. An unbounded supply in one residue class would
force two distinct ordinary times to have the same affine slope.
-/
namespace Collatz

def NoRepeatThrough (d x : Nat) : Prop :=
  ∀ i j, i ≤ d → j ≤ d → steps i x=steps j x → i=j

def NoRepeat (x : Nat) : Prop := ∀ i j, steps i x=steps j x → i=j

def Escapes (x : Nat) : Prop := ∀ M, ∃ N, ∀ j, N ≤ j → M < steps j x

def Cyclic (x : Nat) : Prop := ∃ y, Linked x y ∧ Reaches (step y) y

theorem chart_steps {d i : Nat} (hi : i ≤ d) (x y : Nat) :
    Chart d x y (steps i x) (steps i y) := by
  suffices h : ∀ t, Chart t x y (steps t x) (steps t y) from (h _).grow hi
  intro t
  induction t with
  | zero => exact chart_root _ _ _
  | succ _ ih => exact ih.move .forward

private theorem six_exponents {a b i j : Nat} (h : 6^a*2^i=6^b*2^j) : i=j := by
  have ge {u v m n : Nat} (he : 6^u*2^m=6^v*2^n) : v ≤ u := by
    apply Nat.le_of_not_gt
    intro hlt
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hlt
    rw [Nat.pow_add,Nat.pow_succ,Nat.mul_assoc (6^u),Nat.mul_assoc (6^u)] at he
    have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<6)) he
    have hm := scale_unit (a := 1) (by decide) m
    rw [Nat.mul_one] at hm
    rw [Nat.mul_assoc] at e
    omega
  have he := Nat.le_antisymm (ge h.symm) (ge h)
  subst b
  exact (Nat.pow_right_inj (by decide : 1<2)).mp
    (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<6)) h)

private theorem six_step_difference {d i : Nat} (hi : i ≤ d) (x : Nat) :
    ∃ a, steps i (x+6^d) = steps i x + 6^a*2^(d-i)*3^d := by
  obtain ⟨a,_,ha⟩ := steps_six i x
  have he : 6^d=2^i*(2^(d-i)*3^d) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hi,← Nat.mul_pow]
  exact ⟨a,by rw [he,ha,Nat.mul_assoc]⟩

/-- No enumeration of cycles or orbits is used. -/
theorem no_repeat_large {d x : Nat} (hx : LocalBound d ≤ x) : NoRepeatThrough d x := by
  let y := x+6^d
  have hy : LocalBound d ≤ y := Nat.le_trans hx (Nat.le_add_right _ _)
  have h := matching_of_mod hx hy (by simp [y])
  intro i j hi hj he
  have he' := (h.2 _ _ _ _ (chart_steps hi x y) (chart_steps hj x y)).mp he
  obtain ⟨a,ha⟩ := six_step_difference hi x
  obtain ⟨b,hb⟩ := six_step_difference hj x
  unfold y at he'
  rw [ha,hb,he] at he'
  have eq := Nat.add_left_cancel he'
  have := six_exponents (Nat.mul_right_cancel (Nat.pow_pos (by decide : 0<3)) eq)
  omega

theorem step_steps (i x : Nat) : steps i (step x) = step (steps i x) := by
  have h := steps_add 1 i x
  rw [Nat.add_comm] at h
  exact h.symm

private theorem no_repeat_loop {x : Nat} (h : NoRepeat x) {a : Nat} (ha : Reaches x a)
    {p : Nat} (hp : 0 < p) (he : steps p a=a) : False := by
  obtain ⟨j,rfl⟩ := ha.atTime
  have := h (j+p) j (by rw [steps_add,he])
  omega

/-- The nonrepeating alternative is a property of the whole component. -/
theorem no_repeat_iff_acyclic {x : Nat} (hx : 0<x) : NoRepeat x ↔ ¬ Cyclic x := by
  constructor
  · rintro h ⟨y,hy,hr⟩
    obtain ⟨p,hp⟩ := hr.atTime
    have hloop : steps (1+p) y=y := by rw [steps_add]; exact hp
    obtain ⟨z,hxz,hyz⟩ := (linked_iff_meet hx hy.pos.2).mp hy
    obtain ⟨j,rfl⟩ := hyz.atTime
    apply no_repeat_loop h hxz (by omega : 0 < 1+p)
    rw [← steps_add,Nat.add_comm,steps_add,hloop]
  · intro h
    have aux (i j : Nat) (hlt : i<j) (he : steps i x=steps j x) : False := by
      obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hlt
      rw [steps_add] at he
      have hp : steps p (step (steps i x))=steps i x := by
        exact he.symm
      exact h ⟨steps i x,(steps_reach i x).linked hx,Reaches.of_eq hp⟩
    intro i j he
    exact Nat.le_antisymm (Nat.le_of_not_gt fun hlt => aux j i hlt he.symm)
      (Nat.le_of_not_gt fun hlt => aux i j hlt he)

theorem no_repeat_iff_escapes {x : Nat} : NoRepeat x ↔ Escapes x := by
  constructor
  · intro h M
    have bound (u : Nat) : ∃ N, ∀ j, N ≤ j → u ≤ steps j x := by
      induction u with
      | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
      | succ u ih =>
        obtain ⟨N,hN⟩ := ih
        by_cases he : ∃ i, steps i x=u
        · obtain ⟨i,hi⟩ := he
          refine ⟨N+i+1,?_⟩
          intro j hj
          have := hN j (by omega)
          have hn : steps j x ≠ u := fun e => (show j≠i by omega) (h j i (e.trans hi.symm))
          omega
        · exact ⟨N,fun j hj => Nat.lt_of_le_of_ne (hN j hj) fun e => he ⟨j,e.symm⟩⟩
    exact bound (M+1)
  · intro h
    have aux (i j : Nat) (hlt : i<j) (he : steps i x=steps j x) : False := by
      let p := j-i
      have hp : 0<p := by unfold p; omega
      have loop : steps p (steps i x) = steps i x := by
        rw [← steps_add,show i+p=j by unfold p; omega,he]
      obtain ⟨N,hN⟩ := h (steps i x)
      have repeated (k : Nat) : steps (i+k*p) x = steps i x := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,steps_add _ p,ih,loop]
      have hh := hN (i+N*p) (by have := Nat.le_mul_of_pos_right N hp; omega)
      rw [repeated] at hh
      omega
    intro i j he
    exact Nat.le_antisymm (Nat.le_of_not_gt fun hlt => aux j i hlt he.symm)
      (Nat.le_of_not_gt fun hlt => aux i j hlt he)

end Collatz
