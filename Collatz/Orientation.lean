import Collatz.Incidence

/-!
# Decoding the arrows

At a fork, the two incoming neighbors do not occur together in any
triple. This singles out the outgoing neighbor. Once x points to y,
every other neighbor of x points to x. These two rules use neither
integer labels nor an order on the edges.
-/
namespace Collatz

inductive Points : Nat → Nat → Prop where
  | fork {x y p q : Nat}
      (hy : Neighbor x y) (hp : Neighbor x p) (hq : Neighbor x q)
      (hyp : y ≠ p) (hyq : y ≠ q) (hpq : p ≠ q) (missing : ¬ Together p q) :
      Points x y
  | incoming {x y p : Nat} (hxy : Points x y) (hp : Neighbor x p) (hne : p ≠ y) :
      Points p x

theorem predecessor_cases {p x : Nat} (h : step p=x) : p=2*x ∨ p%2=1 ∧ 3*p+1=x := by
  unfold step at h
  split at h <;> omega

theorem predecessors_separate {x p q : Nat} (hp : 0<p) (hq : 0<q)
    (hp' : step p=x) (hq' : step q=x) : ¬ Together p q := by
  intro h
  have := h.arc
  have := three_uniform hp
  have := three_uniform hq
  grind

private theorem incoming_of_missing {x p q : Nat}
    (hp : Neighbor x p) (hq : Neighbor x q) (hne : p ≠ q) (hm : ¬ Together p q) :
    step p=x := by
  rcases (neighbor_iff.mp hp).2.2 with he | he
  · have hq' : step q=x := (neighbor_iff.mp hq).2.2.resolve_left (by omega)
    have h := (triple_step hq.together.pos.2).rotate.rotate
    rw [hq',he] at h
    exact False.elim (hm ⟨x,h⟩)
  · exact he

theorem Points.sound {x y : Nat} (h : Points x y) : 0 < x ∧ step x = y := by
  induction h with
  | fork hy hp hq hyp hyq hpq hm =>
    refine ⟨hy.together.pos.1,?_⟩
    have h₁ := predecessor_cases (incoming_of_missing hp hq hpq hm)
    have h₂ := predecessor_cases (incoming_of_missing hq hp (Ne.symm hpq) (fun h => hm h.symm))
    rcases (neighbor_iff.mp hy).2.2 with h | h
    · exact h
    · have := predecessor_cases h
      omega
  | incoming _ hp hne ih =>
    exact ⟨hp.together.pos.2,(neighbor_iff.mp hp).2.2.resolve_left (by omega)⟩

/-- An odd input creates a fork at its successor. -/
theorem odd_fork {n : Nat} (hn : n%2=1) : Points (step n) (step (step n)) := by
  have hp : 0 < n := by omega
  have hx := step_pos hp
  have hd : 0 < 2*step n := by omega
  have ht := neighbor_step hd
  have h₁ := (three_uniform hd).2.1
  rw [step_double] at ht h₁
  have hne : 2*step n ≠ n := by omega
  exact .fork (neighbor_step hx) ht.symm (neighbor_step hp).symm (Ne.symm h₁)
    (Ne.symm (three_uniform hp).2.1) hne (predecessors_separate hd hp (step_double _) rfl)

/-- Descent is only through factors of two. The odd case is local. -/
theorem points_step {x : Nat} (hx : 0 < x) : Points x (step x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have parent : Points (step x) (step (step x)) := by
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · exact ih _ (by simp [step,he]; omega) (step_pos hx)
      · exact odd_fork ho
    exact parent.incoming (neighbor_step hx).symm (three_uniform hx).2.1

/-- Every ordinary arrow is logically recoverable from incidence alone. -/
theorem points_iff {x y : Nat} : Points x y ↔ 0 < x ∧ step x=y := by
  refine ⟨Points.sound,?_⟩
  rintro ⟨hx,rfl⟩
  exact points_step hx

/-- Relabel the vertices by a permutation preserving precisely the
unordered triples. No values, edges or directions are fixed in advance.
Zero is an isolated placeholder for the positive-vertex representation. -/
structure Relabel (f : Nat → Nat) : Prop where
  inj : Function.Injective f
  onto : Function.Surjective f
  edges : ∀ x y z, Triple (f x) (f y) (f z) ↔ Triple x y z

theorem Relabel.ne {f : Nat → Nat} (hf : Relabel f) {x y : Nat} (h : x ≠ y) : f x ≠ f y :=
  fun he => h (hf.inj he)

theorem Relabel.together {f : Nat → Nat} (hf : Relabel f) (x y : Nat) :
    Together (f x) (f y) ↔ Together x y := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,rfl⟩ := hf.onto z
    exact ⟨u,(hf.edges _ _ _).mp hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨f z,(hf.edges _ _ _).mpr hz⟩

theorem Relabel.shared {f : Nat → Nat} (hf : Relabel f) (x y : Nat) :
    Shared (f x) (f y) ↔ Shared x y := by
  constructor
  · rintro ⟨z,w,hne,hz,hw⟩
    obtain ⟨u,rfl⟩ := hf.onto z
    obtain ⟨v,rfl⟩ := hf.onto w
    exact ⟨u,v,fun h => hne (congrArg f h),(hf.edges _ _ _).mp hz,(hf.edges _ _ _).mp hw⟩
  · rintro ⟨z,w,hne,hz,hw⟩
    exact ⟨f z,f w,hf.ne hne,(hf.edges _ _ _).mpr hz,(hf.edges _ _ _).mpr hw⟩

theorem Relabel.bare {f : Nat → Nat} (hf : Relabel f) {x : Nat} (h : Bare x) :
    Bare (f x) := by
  intro z
  obtain ⟨y,rfl⟩ := hf.onto z
  exact fun he => h y ((hf.shared _ _).mp he)

theorem Relabel.neighbor {f : Nat → Nat} (hf : Relabel f) {x y : Nat} (h : Neighbor x y) :
    Neighbor (f x) (f y) := by
  rcases h with h | ⟨h,hb⟩
  · exact .inl ((hf.shared _ _).mpr h)
  · exact .inr ⟨(hf.together _ _).mpr h,hb.imp hf.bare hf.bare⟩

theorem Relabel.points {f : Nat → Nat} (hf : Relabel f) {x y : Nat} (h : Points x y) :
    Points (f x) (f y) := by
  induction h with
  | fork hy hp hq hyp hyq hpq hm =>
    exact .fork (hf.neighbor hy) (hf.neighbor hp) (hf.neighbor hq)
      (hf.ne hyp) (hf.ne hyq) (hf.ne hpq) (fun h => hm ((hf.together _ _).mp h))
  | incoming _ hp hne ih => exact .incoming ih (hf.neighbor hp) (hf.ne hne)

theorem Relabel.pos {f : Nat → Nat} (hf : Relabel f) {x : Nat} (hx : 0<x) : 0<f x :=
  (hf.points (points_step hx)).sound.1

theorem Relabel.commutes {f : Nat → Nat} (hf : Relabel f) {x : Nat} (hx : 0 < x) :
    step (f x) = f (step x) := (hf.points (points_step hx)).sound.2

end Collatz
