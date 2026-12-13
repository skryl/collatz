import Collatz.Acyclic
import Collatz.BallMap

/-!
# A finite neighborhood can certify every fixed return

The direction at a root below 2^k can be read with k+3 layers to
spare. Once known, its direction propagates forward one layer at a
time. This gives an explicit radius detecting any given return.
-/
namespace Collatz

variable {r x y : Nat} {R : Nat → Nat → Prop}

theorem BallMap.predecessor (h : BallMap r x y R) {u v a b t : Nat}
    (ht : t+2 ≤ r) (hu : Ball t x u) (f : R u v) (g : R a b)
    (hs : R (step u) (step v)) (he : step a=u) : step b=v := by
  have hp := (h.inside _ _ g).1.pos
  have ha : Neighbor u a := by rw [← he]; exact (neighbor_step hp).symm
  have hb := (neighbor_iff.mp (h.neighbor ht hu f g ha)).2.2
  have hne : a ≠ step u := by rw [← he]; exact (three_uniform hp).2.1
  exact hb.resolve_left (fun e => hne ((h.eqv _ _ _ _ g hs).mpr e.symm))

/-- Transport the fork at the successor of an odd input, including
the negative test that its two predecessors never occur together. -/
private theorem map_odd_fork (h : BallMap r x y R) {n v u t : Nat}
    (ht : t+3 ≤ r) (hn : Ball t x n) (ho : n%2=1)
    (f : R n v) (g : R (step n) u) : R (step (step n)) (step u) := by
  have hp := hn.pos
  have ha := hn.follow
  have hd : 0 < 2*step n := by have := ha.pos; omega
  have near := neighbor_step hd
  have hne := (three_uniform hd).2.1
  rw [step_double] at near hne
  have hc := ha.extend near.symm.together
  obtain ⟨w,hw⟩ := h.left _ (ha.follow.grow (by omega))
  obtain ⟨z,hz⟩ := h.left _ (hc.grow (by omega))
  have h₁ := h.neighbor ht ha g hw (neighbor_step ha.pos)
  have h₂ := h.neighbor ht ha g hz near.symm
  have h₃ := h.neighbor ht ha g f (neighbor_step hp).symm
  have hm := predecessors_separate hd hp (step_double _) rfl
  have miss : ¬ Together z v :=
    fun e => hm (h.symm.together ht (h.distance (by omega) hc hz) hz f e)
  have p : Points u w := .fork h₁ h₂ h₃
    (fun e => hne ((h.eqv _ _ _ _ hz hw).mpr e.symm))
    (fun e => (three_uniform hp).2.1 ((h.eqv _ _ _ _ f hw).mpr e.symm))
    (fun e => (show 2*step n ≠ n by omega) ((h.eqv _ _ _ _ hz f).mpr e)) miss
  rwa [p.sound.2]

theorem BallMap.next (h : BallMap r x y R) {u v t k : Nat}
    (ht : t+k+3 ≤ r) (hu : Ball t x u) (f : R u v) (hb : u < 2^k) :
    R (step u) (step v) := by
  induction k generalizing t u v with
  | zero => have := hu.pos; simp at hb; omega
  | succ k ih =>
    obtain ⟨w,g⟩ := h.left _ (hu.follow.grow (by omega))
    have p : R (step (step u)) (step w) := by
      rcases Nat.mod_two_eq_zero_or_one u with he | ho
      · apply ih (t := t+1) (by omega) hu.follow g
        rw [Nat.pow_succ'] at hb
        simp only [step,he,ite_true]
        omega
      · exact map_odd_fork h (by omega) hu ho f g
    have he := h.predecessor (by omega) hu.follow g f p rfl
    rwa [he]

/-- An oriented pair identifies its successor in the next triple.
The endpoints of that triple cannot both be predecessors of its middle. -/
theorem BallMap.next_pair (h : BallMap r x y R) {a b t : Nat}
    (ht : t+3 ≤ r) (ha : Ball t x a) (f : R a b) (g : R (step a) (step b)) :
    R (step (step a)) (step (step b)) := by
  obtain ⟨c,hc⟩ := h.left _ (ha.follow.follow.grow (by omega))
  have near := h.neighbor ht ha.follow g hc (neighbor_step ha.follow.pos)
  have joint := h.together (by omega) ha f hc
    (show Together a (step (step a)) from ⟨_,(triple_step ha.pos).rotate.rotate.swap⟩)
  have e : step (step b)=c := (neighbor_iff.mp near).2.2.resolve_right fun he =>
    predecessors_separate joint.pos.1 joint.pos.2 rfl he joint
  rwa [e]

theorem BallMap.iterate_pair (h : BallMap r x y R) {k i : Nat} (hx : x < 2^k)
    (hr : k+3 ≤ r) (hi : i+2 ≤ r) :
    R (steps i x) (steps i y) ∧ R (step (steps i x)) (step (steps i y)) := by
  have hp := (h.inside _ _ h.root).1.pos
  induction i with
  | zero => exact ⟨h.root,h.next (by omega) (ball_center hp 0) h.root hx⟩
  | succ i ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    exact ⟨g,h.next_pair (by omega) (ball_steps hp i) f g⟩

theorem SameBall.return_visible {k i j : Nat} (h : SameBall r x y)
    (hx : x < 2^k) (hr : k+3 ≤ r) (hi : i+2 ≤ r) (hj : j+2 ≤ r) :
    steps i x=steps j x ↔ steps i y=steps j y := by
  obtain ⟨_,H⟩ := h
  exact H.eqv _ _ _ _ (H.iterate_pair hx hr hi).1 (H.iterate_pair hx hr hj).1

/-- Every finite radius at this root occurs at unboundedly many
distinct centers. This uses the three-node hypergraph alone. -/
def RecurrentType (x : Nat) : Prop := ∀ r K, ∃ y, K < y ∧ SameBall r x y

/-- Exact characterization of divergence by rooted neighborhoods.
The word "recurrent" here refers to copies of a neighborhood, not
returns of the directed trajectory. -/
theorem escapes_iff_recurrent {x : Nat} (hx : 0<x) : Escapes x ↔ RecurrentType x := by
  constructor
  · intro he r K
    obtain ⟨z,hz,_,hh⟩ := escaping_copy hx he hx r K
    exact ⟨z,hz,hh⟩
  · intro h
    apply no_repeat_iff_escapes.mp
    intro i j he
    obtain ⟨y,hy,hh⟩ := h (x+i+j+3) (LocalBound (i+j))
    have e := (hh.return_visible (k := x) (i := i) (j := j)
      Nat.lt_two_pow_self (by omega) (by omega) (by omega)).mp he
    exact no_repeat_large (Nat.le_of_lt hy) i j (by omega) (by omega) e

theorem cyclic_iff_bounded_type {x : Nat} (hx : 0<x) :
    Cyclic x ↔ ∃ r K, ∀ y, SameBall r x y → y ≤ K := by
  have h := (no_repeat_iff_escapes.symm.trans (no_repeat_iff_acyclic hx))
  have e := (escapes_iff_recurrent hx).symm.trans h
  constructor
  · intro hc
    obtain ⟨r,hr⟩ := Classical.not_forall.mp (show ¬ RecurrentType x from fun hr => (e.mp hr) hc)
    obtain ⟨K,hK⟩ := Classical.not_forall.mp hr
    exact ⟨r,K,fun y hy => Nat.le_of_not_gt fun hgt => hK ⟨y,hgt,hy⟩⟩
  · rintro ⟨r,K,H⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨z,hz,he⟩ := e.mpr hn r K
    exact Nat.not_lt_of_ge (H _ he) hz

end Collatz
