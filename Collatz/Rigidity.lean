import Collatz.Orientation

/-!
# The three-node Collatz hypergraph has trivial automorphism group

An incidence permutation commutes with the ordinary step. The branching
pattern detects residues modulo three. At a fork the odd predecessor
contains one more ternary digit of information about the parent. Its
even sibling might be interchanged with it, but their unordered residues
still determine the missing digit. Two doublings avoid a nonunit odd
predecessor.
-/
namespace Collatz

def Branch (x : Nat) : Prop := ∃ p q, p ≠ q ∧ step p=x ∧ step q=x

theorem branch_iff {x : Nat} : Branch x ↔ x%6=4 := by
  constructor
  · rintro ⟨p,q,hne,hp,hq⟩
    have := predecessor_cases hp
    have := predecessor_cases hq
    omega
  · intro hx
    refine ⟨2*x,x/3,by omega,step_double x,?_⟩
    unfold step
    split <;> omega

theorem Relabel.zero {f : Nat → Nat} (hf : Relabel f) : f 0 = 0 := by
  obtain ⟨x,hx⟩ := hf.onto 0
  have he : x=0 := by
    by_cases h : 0<x
    · have := hf.pos h; omega
    · omega
  subst x
  exact hx

theorem Relabel.all_steps {f : Nat → Nat} (hf : Relabel f) (x : Nat) :
    step (f x) = f (step x) := by
  by_cases h : 0<x
  · exact hf.commutes h
  · rw [show x=0 by omega,hf.zero,show step 0=0 by rfl,hf.zero]

theorem Relabel.branch {f : Nat → Nat} (hf : Relabel f) (x : Nat) :
    f x % 6=4 ↔ x%6=4 := by
  rw [← branch_iff,← branch_iff]
  constructor
  · rintro ⟨a,b,hne,ha,hb⟩
    obtain ⟨p,rfl⟩ := hf.onto a
    obtain ⟨q,rfl⟩ := hf.onto b
    rw [hf.all_steps] at ha hb
    exact ⟨p,q,fun h => hne (congrArg f h),hf.inj ha,hf.inj hb⟩
  · rintro ⟨p,q,hne,hp,hq⟩
    exact ⟨f p,f q,hf.ne hne,by rw [hf.all_steps,hp],by rw [hf.all_steps,hq]⟩

theorem Relabel.double_of_unique {f : Nat → Nat} (hf : Relabel f) {x : Nat}
    (hx : x%6 ≠ 4) : f (2*x) = 2*f x := by
  have hu : ¬ Branch (f x) := fun h => hx ((hf.branch x).mp (branch_iff.mp h))
  apply Classical.byContradiction
  intro hne
  exact hu ⟨_,_,hne,by rw [hf.all_steps,step_double],step_double _⟩

private theorem double_branch (x : Nat) : (2*x)%6=4 ↔ x%3=2 := by
  rw [show 6=2*3 by rfl,Nat.mul_mod_mul_left]
  omega

private theorem quad_branch (x : Nat) : (2*(2*x))%6=4 ↔ x%3=1 := by
  rw [double_branch,Nat.mul_mod]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with he | he | he <;> rw [he] <;> decide

/-- The first fork occurs at the vertex itself, one or two doublings
later, or never. These cases detect the residue modulo three. -/
theorem Relabel.mod_three {f : Nat → Nat} (hf : Relabel f) (x : Nat) : f x%3 = x%3 := by
  have h₁ := hf.branch x
  by_cases h : x%6=4
  · omega
  have h₂ := hf.branch (2*x)
  rw [hf.double_of_unique h] at h₂
  by_cases h' : 2*x%6=4
  · omega
  have h₃ := hf.branch (2*(2*x))
  rw [hf.double_of_unique h',hf.double_of_unique h,quad_branch,quad_branch] at h₃
  rw [double_branch,double_branch] at h₂
  omega

private theorem unscale {f : Nat → Nat} {x d : Nat} (he : f (2*x)=2*f x)
    (h : f (2*x)%3^d = (2*x)%3^d) : f x%3^d=x%3^d := by
  rw [he] at h
  exact cancel_double (by rw [Nat.pow_mod]; simp) _ _ h

/-- Read the extra digit at a fork with an odd unit predecessor q.
Even when the two predecessors are exchanged, the residue of the
even one is already known, so it cancels from the unordered pair. -/
private theorem lift_unit_child {f : Nat → Nat} (hf : Relabel f) {d q : Nat}
    (H : ∀ n, n%3 ≠ 0 → f n%3^d=n%3^d) (ho : q%2=1) (hu : q%3≠0) :
    f (3*q+1)%3^(d+1) = (3*q+1)%3^(d+1) := by
  let x := 3*q+1
  let v := f x/3
  have hx : x%6=4 := by unfold x; omega
  have hb := (hf.branch x).mpr hx
  have hv : f x=3*v+1 := by unfold v; omega
  have hq : step (f q) = f x := by rw [hf.all_steps]; simp [step,ho,x]
  have hp : step (f (2*x)) = f x := by rw [hf.all_steps,step_double]
  have hmul : (2*f x)%3^d=(2*x)%3^d := by
    rw [Nat.mul_mod,H x (by omega),← Nat.mul_mod]
  have digit : v%3^d=q%3^d := by
    rcases predecessor_cases hq with he | he
    · have hne := hf.ne (show q ≠ 2*x by unfold x; omega)
      have := predecessor_cases hp
      have eq : v=f (2*x) := by omega
      rw [eq,H _ (by omega),← hmul,← he,H _ hu]
    · rw [show v=f q by omega,H _ hu]
  change f x % 3^(d+1) = (3*q+1) % 3^(d+1)
  rw [hv,Nat.pow_succ',Nat.add_mod,Nat.mul_mod_mul_left,digit,
    ← Nat.mul_mod_mul_left,← Nat.add_mod]

/-- If q is a multiple of three, the two predecessors can already
be distinguished. Move to 4*x whose odd predecessor is 4*q+1. -/
private theorem lift_fork {f : Nat → Nat} (hf : Relabel f) {d x : Nat}
    (H : ∀ n, n%3 ≠ 0 → f n%3^d=n%3^d) (hx : x%6=4) :
    f x%3^(d+1) = x%3^(d+1) := by
  let q := x/3
  have he : 3*q+1=x := by unfold q; omega
  have ho : q%2=1 := by omega
  by_cases hu : q%3 ≠ 0
  · simpa only [he] using lift_unit_child hf H ho hu
  have h₁ := hf.mod_three q
  have h₂ := (hf.branch x).mpr hx
  have hq : step (f q)=f x := by rw [hf.all_steps]; simp [step,ho,he]
  have hp : step (f (2*x))=f x := by rw [hf.all_steps,step_double]
  have e : f (2*x)=2*f x := by
    have hne := hf.ne (show q ≠ 2*x by omega)
    have := predecessor_cases hq
    have := predecessor_cases hp
    omega
  apply unscale e
  apply unscale (hf.double_of_unique (by omega))
  have hw := lift_unit_child hf H (q := 4*q+1) (by omega) (by omega)
  rwa [show 3*(4*q+1)+1=2*(2*x) by omega] at hw

theorem Relabel.unit_mod {f : Nat → Nat} (hf : Relabel f) (d n : Nat) (hu : n%3≠0) :
    f n%3^d=n%3^d := by
  induction d generalizing n with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    by_cases h : n%6=4
    · exact lift_fork hf ih h
    apply unscale (hf.double_of_unique h)
    by_cases h' : 2*n%6=4
    · exact lift_fork hf ih h'
    apply unscale (hf.double_of_unique h')
    exact lift_fork hf ih ((quad_branch n).mpr (by rw [double_branch] at h'; omega))

theorem Relabel.unit_fixed {f : Nat → Nat} (hf : Relabel f) {n : Nat} (hu : n%3≠0) :
    f n=n := by
  let d := n+f n
  have hd : d < 3^d := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) d)
  have h := hf.unit_mod d n hu
  rw [Nat.mod_eq_of_lt (show f n < 3^d by unfold d at *; omega),
    Nat.mod_eq_of_lt (show n < 3^d by unfold d at *; omega)] at h
  exact h

/-- No nonidentity permutation preserves the unordered triples. The
conclusion applies on the entire hypergraph, without a connectivity
assumption or any prescribed value for the permutation. -/
theorem triple_rigidity {f : Nat → Nat} (hf : Relabel f) (n : Nat) : f n=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n=0
    · rw [hz,hf.zero]
    by_cases hu : n%3≠0
    · exact hf.unit_fixed hu
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h : n=2*(n/2) := by omega
      have e := hf.double_of_unique (x := n/2) (by omega)
      rw [ih (n/2) (by omega),← h] at e
      exact e
    · have hs : step n = 3*n+1 := by simp [step,ho]
      have h := hf.all_steps n
      rw [hs,hf.unit_fixed (n := 3*n+1) (by omega)] at h
      have hne := hf.ne (show n≠2*(3*n+1) by omega)
      rw [hf.unit_fixed (n := 2*(3*n+1)) (by omega)] at hne
      have := predecessor_cases h
      omega

end Collatz
