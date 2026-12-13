import Collatz.LongRays
import Collatz.Density

/-!
# Frequencies of rooted ball types

A radius is fixed before counting. The number of occurrences below X
differs by a bounded amount from a rational multiple of X. The numerator
is the number of occurrences in one explicit period past the threshold.
No positive-density theorem about convergence is needed here.
-/
namespace Collatz

theorem SameBall.refl {x : Nat} (hx : 0<x) (r : Nat) : SameBall r x x := by
  let R := fun u v => Ball r x u ∧ u=v
  refine ⟨R,⟨ball_center hx _,rfl⟩,?_,fun u hu => ⟨u,hu,rfl⟩,fun v hv => ⟨v,hv,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨hu,rfl⟩; exact ⟨hu,hu⟩
  · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact Iff.rfl
  · rintro _ _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩; exact Iff.rfl

theorem SameBall.symm {r x y : Nat} (h : SameBall r x y) : SameBall r y x := by
  obtain ⟨_,g⟩ := h
  exact ⟨_,g.symm⟩

theorem SameBall.trans {r x y z : Nat} (h : SameBall r x y) (g : SameBall r y z) :
    SameBall r x z := by
  obtain ⟨R,H⟩ := h
  obtain ⟨S,G⟩ := g
  refine ⟨fun u w => ∃ v, R u v ∧ S v w,⟨y,H.root,G.root⟩,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨_,f,k⟩
    exact ⟨(H.inside _ _ f).1,(G.inside _ _ k).2⟩
  · intro u hu
    obtain ⟨v,hv⟩ := H.left _ hu
    obtain ⟨w,hw⟩ := G.left _ (H.inside _ _ hv).2
    exact ⟨w,v,hv,hw⟩
  · intro w hw
    obtain ⟨v,hv⟩ := G.right _ hw
    obtain ⟨u,hu⟩ := H.right _ (G.inside _ _ hv).1
    exact ⟨u,v,hu,hv⟩
  · rintro _ _ _ _ ⟨_,f,k⟩ ⟨_,f',k'⟩
    exact (H.eqv _ _ _ _ f f').trans (G.eqv _ _ _ _ k k')
  · rintro _ _ _ _ _ _ ⟨_,f,k⟩ ⟨_,f',k'⟩ ⟨_,f'',k''⟩
    exact (H.triples _ _ _ _ _ _ f f' f'').trans (G.triples _ _ _ _ _ _ k k' k'')

/-- Integer formulation of density a/p with bounded discrepancy. -/
def Frequency (P : Nat → Prop) (a p : Nat) : Prop :=
  0 < p ∧ ∃ E : Nat, ∀ X, a*X ≤ p*tally P 0 X+E ∧ p*tally P 0 X ≤ a*X+E

theorem Frequency.lower {P : Nat → Prop} {a p : Nat} (hf : Frequency P a p) (ha : 0<a) :
    LowerDensity P := by
  obtain ⟨hp,E,H⟩ := hf
  refine ⟨2*p,2*E,by omega,?_⟩
  intro X hx
  have := Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (H X).1
  rw [Nat.mul_assoc]
  omega

open scoped Classical

theorem tally_translate {P : Nat → Prop} {n s t : Nat}
    (h : ∀ i, i<n → (P (s+i) ↔ P (t+i))) : tally P s n = tally P t n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_add,tally_add P t,ih (fun i hi => h i (by omega))]
    have he := h n (by omega)
    congr 1
    by_cases hp : P (s+n)
    · simp [tally,List.range',hp,he.mp hp]
    · simp [tally,List.range',hp,show ¬ P (t+n) from fun e => hp (he.mpr e)]

theorem periodic_frequency {P : Nat → Prop} {N p : Nat} (hp : 0<p)
    (h : ∀ u v, N≤u → N≤v → u%p=v%p → (P u ↔ P v)) :
    Frequency P (tally P N p) p := by
  let a := tally P N p
  have periodic (k : Nat) : tally P N (p*k)=a*k := by
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      rw [Nat.mul_succ,tally_add,ih,Nat.mul_succ a]
      apply congrArg (a*k+·)
      apply tally_translate
      intro i _
      apply h _ _ (by omega) (by omega)
      rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]
  have lo (k : Nat) : a*k ≤ tally P 0 (p*k)+N := by
    have eq := tally_add P 0 N (p*k)
    rw [Nat.zero_add,periodic,Nat.add_comm N,tally_add] at eq
    have := tally_le P (0+p*k) N
    omega
  have hi (k : Nat) : tally P 0 (p*k) ≤ N+a*k := by
    have e := tally_mono P 0 (Nat.le_add_left (p*k) N)
    rw [tally_add,Nat.zero_add,periodic] at e
    exact Nat.le_trans e (Nat.add_le_add_right (tally_le _ _ _) _)
  refine ⟨hp,p*(N+a),?_⟩
  intro X
  let k := X/p
  have hl : p*k ≤ X := Nat.mul_div_le X p
  have hu : X ≤ p*(k+1) := Nat.le_of_lt (Nat.lt_mul_div_succ X hp)
  constructor
  · have ha : a*k ≤ tally P 0 X+N :=
      Nat.le_trans (lo k) (Nat.add_le_add_right (tally_mono P 0 hl) _)
    calc
      _ ≤ a*(p*(k+1)) := Nat.mul_le_mul_left _ hu
      _ = p*(a*k+a) := by rw [Nat.mul_left_comm a, Nat.mul_succ a]
      _ ≤ p*(tally P 0 X+N+a) := Nat.mul_le_mul_left _ (Nat.add_le_add_right ha _)
      _ = _ := by rw [Nat.add_assoc,Nat.mul_add]
  · calc
      _ ≤ p*(N+a*(k+1)) := Nat.mul_le_mul_left _ (Nat.le_trans (tally_mono P 0 hu) (hi _))
      _ = a*(p*k)+p*(N+a) := by rw [Nat.mul_succ a,Nat.add_left_comm,Nat.mul_add,Nat.mul_left_comm]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _

def ballPeriod (r : Nat) := 6^(2*r+2)
def ballThreshold (r : Nat) := LocalBound (2*r+2)
noncomputable def copiesPerPeriod (r x : Nat) :=
  tally (SameBall r x) (ballThreshold r) (ballPeriod r)

theorem ball_frequency (r x : Nat) :
    Frequency (SameBall r x) (copiesPerPeriod r x) (ballPeriod r) := by
  apply periodic_frequency (Nat.pow_pos (by decide))
  intro u v hu hv he
  have h := ball_period (r := r) hu hv he
  exact ⟨fun g => g.trans h,fun g => g.trans h.symm⟩

theorem LowerDensity.unbounded {P : Nat → Prop} (h : LowerDensity P) (K : Nat) :
    ∃ y, K<y ∧ P y := by
  obtain ⟨_,_,H⟩ := h.annular
  obtain ⟨xs,_,hl,hxs⟩ := H (K+1) (by omega)
  cases xs with
  | nil => simp at hl
  | cons x _ =>
    obtain ⟨hx,_,he⟩ := hxs x (by simp)
    exact ⟨x,hx,he⟩

theorem positive_copies_of_escape {x : Nat} (hx : 0<x) (he : Escapes x) (r : Nat) :
    0 < copiesPerPeriod r x := by
  let N := ballThreshold r
  let p := ballPeriod r
  have hp : 0<p := Nat.pow_pos (by decide)
  obtain ⟨y,hy,hh⟩ := (escapes_iff_recurrent hx).mp he r N
  let u := N+(y-N)%p
  have hu : u<N+p := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
  have hmod : y%p=u%p := by
    unfold u
    rw [Nat.add_mod_mod,Nat.add_sub_of_le (Nat.le_of_lt hy)]
  have hu' : N≤u := Nat.le_add_right _ _
  have h' := hh.trans (ball_period (r := r) (Nat.le_of_lt hy) hu' hmod)
  have hl : [u].length ≤ tally (SameBall r x) N p := by
    apply list_le_tally (by simp)
    intro z hz
    simp at hz
    subst z
    exact ⟨hu',hu,h'⟩
  exact hl

theorem escapes_iff_positive_frequency {x : Nat} (hx : 0<x) :
    Escapes x ↔ ∀ r, 0 < copiesPerPeriod r x := by
  refine ⟨positive_copies_of_escape hx,?_⟩
  intro h
  exact (escapes_iff_recurrent hx).mpr (fun r => ((ball_frequency r x).lower (h r)).unbounded)

end Collatz
