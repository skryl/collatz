import Collatz.Balls

/-!
# What a ball isomorphism preserves in its interior

The edge relation is exact throughout the ball. A co-occurrence test
needs room for its third vertex. The test for a bare endpoint needs
one further layer when carried out at the other end of a pair.
-/
namespace Collatz

theorem Ball.grow {t r x u : Nat} (h : Ball t x u) (ht : t ≤ r) : Ball r x u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact h
  | succ _ ih => exact .inl ih

theorem Ball.extend {t x u a : Nat} (h : Ball t x u) (ht : Together u a) :
    Ball (t+1) x a := .inr ⟨u,h,ht⟩

theorem Ball.follow {t x u : Nat} (h : Ball t x u) : Ball (t+1) x (step u) :=
  h.extend (neighbor_step h.pos).together

theorem ball_steps {x : Nat} (hx : 0<x) (n : Nat) : Ball n x (steps n x) := by
  induction n with
  | zero => exact ball_center hx _
  | succ n ih => exact ih.follow

theorem Shared.together {u a : Nat} (h : Shared u a) : Together u a := by
  obtain ⟨z,_,_,hz,_⟩ := h
  exact ⟨z,hz⟩

variable {r x y : Nat} {R : Nat → Nat → Prop}

theorem BallMap.symm (h : BallMap r x y R) : BallMap r y x (fun a b => R b a) where
  root := h.root
  inside := fun _ _ g => (h.inside _ _ g).symm
  left := h.right
  right := h.left
  eqv := fun _ _ _ _ g k => (h.eqv _ _ _ _ g k).symm
  triples := fun _ _ _ _ _ _ g k e => (h.triples _ _ _ _ _ _ g k e).symm

theorem BallMap.together (h : BallMap r x y R) {u v a b t : Nat}
    (ht : t+1 ≤ r) (hu : Ball t x u) (f : R u v) (g : R a b) (he : Together u a) :
    Together v b := by
  obtain ⟨c,hc⟩ := he
  have huc : Together u c := ⟨a,hc.rotate.rotate.swap⟩
  obtain ⟨e,hh⟩ := h.left c ((hu.extend huc).grow ht)
  exact ⟨e,(h.triples _ _ _ _ _ _ f g hh).mp hc⟩

theorem BallMap.distance (h : BallMap r x y R) {u v t : Nat}
    (ht : t ≤ r) (hu : Ball t x u) (f : R u v) : Ball t y v := by
  induction t generalizing u v with
  | zero =>
    have e := (h.eqv _ _ _ _ f h.root).mp hu.2
    exact ⟨(h.inside _ _ h.root).2.pos,e⟩
  | succ t ih =>
    rcases hu with hu | ⟨a,ha,he⟩
    · exact .inl (ih (by omega) hu f)
    · obtain ⟨b,g⟩ := h.left a (ha.grow (by omega))
      exact (ih (by omega) ha g).extend (h.together ht ha g f he)

theorem BallMap.shared (h : BallMap r x y R) {u v a b t : Nat}
    (ht : t+1 ≤ r) (hu : Ball t x u) (f : R u v) (g : R a b) (he : Shared u a) :
    Shared v b := by
  obtain ⟨c,d,hne,hc,hd⟩ := he
  have huc : Together u c := ⟨a,hc.rotate.rotate.swap⟩
  have hud : Together u d := ⟨a,hd.rotate.rotate.swap⟩
  obtain ⟨e,fe⟩ := h.left c ((hu.extend huc).grow ht)
  obtain ⟨j,fj⟩ := h.left d ((hu.extend hud).grow ht)
  exact ⟨e,j,fun eq => hne ((h.eqv _ _ _ _ fe fj).mpr eq),
    (h.triples _ _ _ _ _ _ f g fe).mp hc,(h.triples _ _ _ _ _ _ f g fj).mp hd⟩

theorem BallMap.bare (h : BallMap r x y R) {u v t : Nat}
    (ht : t+1 ≤ r) (hu : Ball t x u) (f : R u v) (he : Bare u) : Bare v := by
  intro b hb
  have hv := h.distance (by omega) hu f
  obtain ⟨a,g⟩ := h.right b ((hv.extend hb.together).grow ht)
  exact he a (h.symm.shared ht hv f g hb)

theorem BallMap.neighbor (h : BallMap r x y R) {u v a b t : Nat}
    (ht : t+2 ≤ r) (hu : Ball t x u) (f : R u v) (g : R a b) (he : Neighbor u a) :
    Neighbor v b := by
  rcases he with he | ⟨he,hb⟩
  · exact .inl (h.shared (by omega) hu f g he)
  · refine .inr ⟨h.together (by omega) hu f g he,?_⟩
    rcases hb with hb | hb
    · exact .inl (h.bare (by omega) hu f hb)
    · exact .inr (h.bare ht (hu.extend he) g hb)

theorem BallMap.restrict (h : BallMap r x y R) {t : Nat} (ht : t ≤ r) :
    BallMap t x y (fun a b => R a b ∧ Ball t x a ∧ Ball t y b) where
  root := ⟨h.root,ball_center (h.inside _ _ h.root).1.pos _,
    ball_center (h.inside _ _ h.root).2.pos _⟩
  inside := fun _ _ g => g.2
  left := by
    intro u hu
    obtain ⟨v,f⟩ := h.left u (hu.grow ht)
    exact ⟨v,f,hu,h.distance ht hu f⟩
  right := by
    intro v hv
    obtain ⟨u,f⟩ := h.right v (hv.grow ht)
    exact ⟨u,f,h.symm.distance ht hv f,hv⟩
  eqv := fun _ _ _ _ f g => h.eqv _ _ _ _ f.1 g.1
  triples := fun _ _ _ _ _ _ f g k => h.triples _ _ _ _ _ _ f.1 g.1 k.1

theorem SameBall.restrict {t : Nat} (h : SameBall r x y) (ht : t ≤ r) : SameBall t x y := by
  obtain ⟨_,f⟩ := h
  exact ⟨_,f.restrict ht⟩

end Collatz
