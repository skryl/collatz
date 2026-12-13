import Collatz.LocalMaps

/-!
# Actual rooted neighborhoods in the three-node hypergraph

One unit of distance means crossing one unordered triple. The ball
retains all triples contained in its vertices. The comparison is a
bijection of vertices, including all identifications between walks.
-/
namespace Collatz

def Ball : Nat → Nat → Nat → Prop
  | 0, x, u => 0 < x ∧ u=x
  | r+1, x, u => Ball r x u ∨ ∃ v, Ball r x v ∧ Together v u

/-- A rooted isomorphism, written as a relation to avoid extending
the bijection outside its domain. -/
structure BallMap (r x y : Nat) (R : Nat → Nat → Prop) : Prop where
  root : R x y
  inside : ∀ u v, R u v → Ball r x u ∧ Ball r y v
  left : ∀ u, Ball r x u → ∃ v, R u v
  right : ∀ v, Ball r y v → ∃ u, R u v
  eqv : ∀ u v a b, R u v → R a b → (u=a ↔ v=b)
  triples : ∀ u v a b c e, R u v → R a b → R c e → (Triple u a c ↔ Triple v b e)

def SameBall (r x y : Nat) : Prop := ∃ R, BallMap r x y R

theorem ball_center {x : Nat} (hx : 0 < x) (r : Nat) : Ball r x x := by
  induction r with
  | zero => exact ⟨hx,rfl⟩
  | succ _ ih => exact .inl ih

theorem Ball.pos {r x u : Nat} (h : Ball r x u) : 0 < u := by
  induction r generalizing u with
  | zero => exact h.2.symm ▸ h.1
  | succ r ih =>
    rcases h with h | ⟨_,_,ht⟩
    · exact ih h
    · exact ht.pos.2

private theorem chart_back {d x y u v a : Nat} (h : Chart d x y u v)
    (he : step a=u) : ∃ b, Chart (d+1) x y a b := by
  rcases predecessor_cases he with rfl | ⟨ho,ha⟩
  · exact ⟨_,h.move .even⟩
  · have hm : Move.odd.eval u = a := by
      simp only [Move.eval,show u%6=4 by omega,ite_true]
      omega
    rw [← hm]
    exact ⟨_,h.move .odd⟩

private theorem chart_extend {d x y u v a : Nat} (h : Chart d x y u v)
    (ht : Together u a) : ∃ b, Chart (d+2) x y a b := by
  rcases ht.arc with rfl | he | rfl | he
  · exact ⟨_,((h.move .forward).move .stay)⟩
  · obtain ⟨_,g⟩ := chart_back h he
    exact ⟨_,g.move .stay⟩
  · exact ⟨_,(h.move .forward).move .forward⟩
  · obtain ⟨_,g⟩ := chart_back h he
    exact chart_back g rfl

theorem Ball.address {r x u : Nat} (h : Ball r x u) (y : Nat) :
    ∃ v, Chart (2*r) x y u v := by
  induction r generalizing u with
  | zero =>
    rw [h.2]
    exact ⟨y,chart_root _ _ _⟩
  | succ r ih =>
    rw [Nat.mul_succ]
    rcases h with h | ⟨w,hw,ht⟩
    · obtain ⟨v,hv⟩ := ih h
      exact ⟨v,hv.grow (by omega)⟩
    · obtain ⟨_,g⟩ := ih hw
      exact chart_extend g ht

private theorem together_of_two {u a : Nat} (hu : 0<u) (he : step (step u)=a) :
    Together u a := by
  rw [← he]
  exact ⟨_,(triple_step hu).rotate.rotate.swap⟩

private theorem matching_together {d x y u v a b : Nat} (h : Matching (d+2) x y)
    (hu : Chart d x y u v) (ha : Chart d x y a b) (ht : Together u a) :
    Together v b := by
  have hv := ((h.restrict (by omega : d ≤ d+2)).1 _ _ hu).mp ht.pos.1
  have hb := ((h.restrict (by omega : d ≤ d+2)).1 _ _ ha).mp ht.pos.2
  have eq := h.2
  rcases ht.arc with e | e | e | e
  · have he : step v=b := (eq _ _ _ _ ((hu.move .forward).move .stay)
      (ha.grow (by omega))).mp e
    rw [← he]; exact (neighbor_step hv).together
  · have he : step b=v := (eq _ _ _ _ ((ha.move .forward).move .stay)
      (hu.grow (by omega))).mp e
    rw [← he]; exact (neighbor_step hb).together.symm
  · exact together_of_two hv ((eq _ _ _ _ ((hu.move .forward).move .forward)
      (ha.grow (by omega))).mp e)
  · exact (together_of_two hb ((eq _ _ _ _ ((ha.move .forward).move .forward)
      (hu.grow (by omega))).mp e)).symm

private theorem matching_member {d x y u v a b : Nat} (h : Matching (d+2) x y)
    (hu : Chart d x y u v) (ha : Chart d x y a b) (hm : Member u a) :
    Member v b := by
  have e := h.2
  rcases hm with he|he|he
  · exact .inl ((e _ _ _ _ (ha.grow (by omega)) (hu.grow (by omega))).mp he)
  · exact .inr (.inl ((e _ _ _ _ (ha.grow (by omega)) ((hu.move .forward).move .stay)).mp he))
  · exact .inr (.inr ((e _ _ _ _ (ha.grow (by omega)) ((hu.move .forward).move .forward)).mp he))

private theorem matching_triple {d x y u v a b c e : Nat} (h : Matching (d+2) x y)
    (hu : Chart d x y u v) (ha : Chart d x y a b) (hc : Chart d x y c e)
    (ht : Triple u a c) : Triple v b e := by
  obtain ⟨hne,hne',hne'',n,hn,hm,hm',hm''⟩ := ht
  have g := h.restrict (by omega : d ≤ d+2)
  have anchor : n=u ∨ n=a ∨ n=c := by
    unfold Member at *
    grind
  obtain ⟨m,hmn⟩ : ∃ m, Chart d x y n m := by
    rcases anchor with rfl|rfl|rfl
    · exact ⟨v,hu⟩
    · exact ⟨b,ha⟩
    · exact ⟨e,hc⟩
  exact ⟨fun he => hne ((g.2 _ _ _ _ hu ha).mpr he),
    fun he => hne' ((g.2 _ _ _ _ hu hc).mpr he),
    fun he => hne'' ((g.2 _ _ _ _ ha hc).mpr he),m,(g.1 _ _ hmn).mp hn,
    matching_member h hmn hu hm,matching_member h hmn ha hm',matching_member h hmn hc hm''⟩

private theorem matching_ball {r R x y u v : Nat} (h : Matching (2*R+2) x y)
    (hr : r ≤ R) (hu : Chart (2*R) x y u v) (hx : Ball r x u) : Ball r y v := by
  have g := h.restrict (by omega : 2*R ≤ 2*R+2)
  induction r generalizing u v with
  | zero =>
    obtain ⟨hp,rfl⟩ := hx
    have e := (g.2 _ _ _ _ hu (chart_root _ _ _)).mp rfl
    exact ⟨(g.1 _ _ (chart_root _ _ _)).mp hp,e⟩
  | succ r ih =>
    rcases hx with hx | ⟨a,ha,ht⟩
    · exact .inl (ih (by omega) hu hx)
    · obtain ⟨b,hb⟩ := ha.address y
      have hab := hb.grow (by omega : 2*r ≤ 2*R)
      exact .inr ⟨b,ih (by omega) hab ha,matching_together h hab hu ht⟩

theorem Matching.balls {r x y : Nat} (h : Matching (2*r+2) x y) (hx : 0 < x) :
    SameBall r x y := by
  have g := h.restrict (by omega : 2*r ≤ 2*r+2)
  have hy := (g.1 _ _ (chart_root _ _ _)).mp hx
  let R := fun u v => Chart (2*r) x y u v ∧ Ball r x u ∧ Ball r y v
  refine ⟨R,⟨chart_root _ _ _,ball_center hx _,ball_center hy _⟩,fun _ _ e => e.2,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv⟩ := hu.address y
    exact ⟨v,hv,hu,matching_ball h (Nat.le_refl _) hv hu⟩
  · intro v hv
    obtain ⟨u,hu⟩ := hv.address x
    exact ⟨u,hu.symm,matching_ball h.symm (Nat.le_refl _) hu hv,hv⟩
  · exact fun _ _ _ _ hu ha => g.2 _ _ _ _ hu.1 ha.1
  · exact fun _ _ _ _ _ _ hu ha hc => ⟨matching_triple h hu.1 ha.1 hc.1,
      matching_triple h.symm hu.1.symm ha.1.symm hc.1.symm⟩

/-- For each fixed radius, rooted ball types are eventually periodic
with the explicit period and threshold below. -/
theorem ball_period {r x y : Nat} (hx : LocalBound (2*r+2) ≤ x)
    (hy : LocalBound (2*r+2) ≤ y) (he : x%6^(2*r+2) = y%6^(2*r+2)) :
    SameBall r x y := by
  have hp (d : Nat) : 0 < LocalBound d :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)))
  exact (matching_of_mod hx hy he).balls (Nat.lt_of_lt_of_le (hp _) hx)

end Collatz
