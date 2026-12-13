import Collatz.FiniteEvidence
import Collatz.Rigidity

/-!
# What finite predecessor trees reveal

SamePast compares the rooted trees obtained by expanding predecessors
to a bounded depth. It preserves branching and allows all children to
be matched both ways. There are at most two children at any vertex.
No order on siblings is used.
-/
namespace Collatz

def SamePast : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | d+1, x, y =>
    (Branch x ↔ Branch y) ∧
    (∀ p, step p=x → ∃ q, step q=y ∧ SamePast d p q) ∧
    (∀ q, step q=y → ∃ p, step p=x ∧ SamePast d p q)

theorem SamePast.symm {d x y : Nat} (h : SamePast d x y) : SamePast d y x := by
  induction d generalizing x y with
  | zero => trivial
  | succ d ih =>
    refine ⟨h.1.symm,?_,?_⟩
    · intro q hq
      obtain ⟨p,hp,hpq⟩ := h.2.2 q hq
      exact ⟨p,hp,ih hpq⟩
    · intro p hp
      obtain ⟨q,hq,hpq⟩ := h.2.1 p hp
      exact ⟨q,hq,ih hpq⟩

theorem SamePast.restrict {d D x y : Nat} (h : SamePast D x y) (hle : d ≤ D) :
    SamePast d x y := by
  induction d generalizing D x y with
  | zero => trivial
  | succ d ih =>
    cases D with
    | zero => omega
    | succ D =>
      refine ⟨h.1,?_,?_⟩
      · intro p hp
        obtain ⟨q,hq,hpq⟩ := h.2.1 p hp
        exact ⟨q,hq,ih hpq (by omega)⟩
      · intro q hq
        obtain ⟨p,hp,hpq⟩ := h.2.2 q hq
        exact ⟨p,hp,ih hpq (by omega)⟩

theorem SamePast.fork {d x y : Nat} (h : SamePast (d+1) x y) : x%6=4 ↔ y%6=4 :=
  branch_iff.symm.trans (h.1.trans branch_iff)

theorem SamePast.double {d x y : Nat} (h : SamePast (d+1) x y) (hx : x%6≠4) :
    SamePast d (2*x) (2*y) := by
  obtain ⟨q,hq,hpq⟩ := h.2.1 (2*x) (step_double _)
  have he : q=2*y := Classical.byContradiction fun hn =>
    hx (h.fork.mpr (branch_iff.mp ⟨q,2*y,hn,hq,step_double _⟩))
  rwa [← he]

theorem SamePast.mod_three {d x y : Nat} (h : SamePast d x y) (hd : 3 ≤ d) : x%3=y%3 := by
  have g := h.restrict hd
  have b := g.fork
  by_cases hx : x%6=4
  · omega
  have c := (g.double hx).fork
  by_cases h₂ : 2*x%6=4
  · omega
  have e := ((g.double hx).double h₂).fork
  have dbl (n : Nat) : (2*n)%6=4 ↔ n%3=2 := by
    rw [show 6=2*3 by rfl,Nat.mul_mod_mul_left]; omega
  have quad (n : Nat) : (2*(2*n))%6=4 ↔ n%3=1 := by
    rw [dbl,Nat.mul_mod]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with he | he | he <;> rw [he] <;> decide
  rw [dbl,dbl] at c
  rw [quad,quad] at e
  omega

private theorem unique_preimage {x p : Nat} (hx : x%3=0) (hp : step p=x) : p=2*x := by
  have := predecessor_cases hp
  omega

theorem multiples_same_past {x y : Nat} (hx : x%3=0) (hy : y%3=0) (d : Nat) :
    SamePast d x y := by
  induction d generalizing x y with
  | zero => trivial
  | succ d ih =>
    have h : SamePast d (2*x) (2*y) := ih (by omega) (by omega)
    refine ⟨by rw [branch_iff,branch_iff]; omega,?_,?_⟩
    · intro p hp
      rw [unique_preimage hx hp]
      exact ⟨_,step_double _,h⟩
    · intro q hq
      rw [unique_preimage hy hq]
      exact ⟨_,step_double _,h⟩

variable {r x y : Nat} {R : Nat → Nat → Prop}

private theorem lift_predecessor (h : BallMap r x y R) {u v a t : Nat}
    (ht : t+2 ≤ r) (hu : Ball t x u) (f : R u v) (hs : R (step u) (step v))
    (he : step a=u) : ∃ b, R a b ∧ step b=v ∧ Ball (t+1) x a := by
  have hpos : 0<a := by
    by_cases hz : a=0
    · have := hu.pos; rw [hz,show step 0=0 by rfl] at he; omega
    · omega
  have ha := hu.extend (show Together u a by rw [← he]; exact (neighbor_step hpos).together.symm)
  obtain ⟨b,g⟩ := h.left _ (ha.grow (by omega))
  exact ⟨b,g,h.predecessor ht hu f g hs he,ha⟩

private theorem lift_branch (h : BallMap r x y R) {u v t : Nat}
    (ht : t+2 ≤ r) (hu : Ball t x u) (f : R u v) (hs : R (step u) (step v))
    (hb : Branch u) : Branch v := by
  obtain ⟨p,q,hne,hp,hq⟩ := hb
  obtain ⟨a,fa,e,_⟩ := lift_predecessor h ht hu f hs hp
  obtain ⟨b,fb,e',_⟩ := lift_predecessor h ht hu f hs hq
  exact ⟨a,b,fun he => hne ((h.eqv _ _ _ _ fa fb).mpr he),e,e'⟩

theorem ball_steps_two {x : Nat} (hx : 0<x) (i : Nat) :
    Ball ((i+1)/2) x (steps i x) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => exact ball_center hx _
    | 1 => exact ball_steps hx 1
    | n+2 =>
      have h := ih n (by omega)
      rw [show (n+2+1)/2=(n+1)/2+1 by omega]
      exact h.extend ⟨_,(triple_step h.pos).rotate.rotate.swap⟩

private theorem back_ball {a u t x : Nat}
    (hs : Ball (t/2) x (step u)) (hp : 0<a) (he : step a=u) :
    Ball ((t+1+1)/2) x a := by
  rw [show (t+1+1)/2=t/2+1 by omega]
  exact hs.extend (by rw [← he]; exact ⟨_,(triple_step hp).rotate.rotate⟩)

/-- One hyperedge covers two backward steps. Carry both the current
vertex and its successor to avoid charging a layer for every step. -/
theorem BallMap.past (h : BallMap r x y R) {u v t d : Nat}
    (ht : t+d+3 ≤ 2*r) (hu : Ball ((t+1)/2) x u) (hs : Ball (t/2) x (step u))
    (f : R u v) (g : R (step u) (step v)) : SamePast d u v := by
  induction d generalizing u v t with
  | zero => trivial
  | succ d ih =>
    have hv := h.distance (by omega) hu f
    refine ⟨⟨lift_branch h (by omega) hu f g,lift_branch h.symm (by omega) hv f g⟩,?_,?_⟩
    · intro p hp
      obtain ⟨q,k,hq,ha⟩ := lift_predecessor h (by omega) hu f g hp
      exact ⟨q,hq,ih (t := t+1) (by omega) (back_ball hs ha.pos hp)
        (by rw [hp]; exact hu) k (by rw [hp,hq]; exact f)⟩
    · intro q hq
      obtain ⟨p,k,hp,_⟩ := lift_predecessor h.symm (by omega) hv f g hq
      exact ⟨p,hp,ih (t := t+1) (by omega) (back_ball hs (h.inside _ _ k).1.pos hp)
        (by rw [hp]; exact hu) k (by rw [hp,hq]; exact f)⟩

theorem SameBall.past_at {k d i : Nat} (h : SameBall r x y) (hx : x < 2^k)
    (hr : k+3 ≤ r) (hi : i+2 ≤ r) (hd : i+d+5 ≤ 2*r) :
    SamePast d (steps i x) (steps i y) := by
  obtain ⟨_,g⟩ := h
  have hp := (g.inside _ _ g.root).1.pos
  obtain ⟨f,e⟩ := g.iterate_pair hx hr hi
  exact g.past (t := i+2) (by omega) ((ball_steps_two hp i).grow (by omega))
    (ball_steps_two hp (i+1)) f e

end Collatz
