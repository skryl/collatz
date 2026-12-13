import Collatz.Balls
import Collatz.TailWindows

/-!
# Replication of finite neighborhoods across components

Fix the radius first. All sufficiently large rooted ball types occur
arbitrarily far out inside each component. A prescribed finite list of
consecutive roots can be copied with one common translation.
-/
namespace Collatz

/-- Copy all the individual rooted ball types in a block, in order,
into one rich surviving component. The displacement can be required
to be a multiple of m. Balls are taken in the original hypergraph. -/
theorem Rich.copies {N y : Nat} (h : Rich N y) (r L m d x : Nat)
    (hm : 0 < m) (hd : 0 < d) (hx : LocalBound (2*r+2) ≤ x) :
    ∃ M, ∀ X, M ≤ X → ∃ k, BlockWindow L m x d X k ∧
      ∀ i, i ≤ L → Tail N y (x+m*k+i) ∧ SameBall r (x+i) (x+m*k+i) := by
  let p := 6^(2*r+2)
  have hp : 0 < p := Nat.pow_pos (by decide)
  obtain ⟨M,H⟩ := h.window L (m*p) x d (Nat.mul_pos hm hp) hd
  refine ⟨M,?_⟩
  intro X hX
  obtain ⟨k,hw,ht⟩ := H X hX
  refine ⟨p*k,by unfold BlockWindow; rw [← Nat.mul_assoc]; exact hw,?_⟩
  intro i hi
  refine ⟨by rw [← Nat.mul_assoc]; exact ht i hi,ball_period (by omega) (by omega) ?_⟩
  change (x+i)%p = (x+m*(p*k)+i)%p
  rw [Nat.mul_left_comm m p,Nat.add_right_comm x (p*(m*k)),Nat.add_mul_mod_self_left]

theorem Rich.copy {N y : Nat} (h : Rich N y) {r x : Nat}
    (hx : LocalBound (2*r+2) ≤ x) (K : Nat) :
    ∃ z, K < z ∧ Tail N y z ∧ SameBall r x z := by
  obtain ⟨M,H⟩ := h.copies r 0 1 1 x (by decide) (by decide) hx
  obtain ⟨k,hw,ht⟩ := H (M+K) (by omega)
  exact ⟨_,Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw.1,ht 0 (by decide)⟩

/-- The rigidity of the full infinite graph does not carry over
uniformly to fixed-radius neighborhoods. -/
theorem component_copy {r x y : Nat} (hx : LocalBound (2*r+2) ≤ x) (hy : 0<y) (K : Nat) :
    ∃ z, K < z ∧ Linked y z ∧ SameBall r x z := by
  obtain ⟨z,hz,ht,he⟩ := (rich_zero hy).copy hx K
  exact ⟨z,hz,ht.linked,he⟩

/-- Above a finite cutoff the label depends only on the rooted radius-r
ball with all names and arithmetic data removed. -/
def LocalLabel (r : Nat) (P : Nat → Prop) : Prop :=
  ∃ M, ∀ x y, M ≤ x → M ≤ y → SameBall r x y → (P x ↔ P y)

/-- No locally determined cut can separate even the thin rays after
finite deletion. Double a vertex to put the test above its cutoff,
then copy the rooted ball into a single reference component. -/
theorem local_cut_constant {P : Nat → Prop} {N r : Nat} (hp : TailInvariant N P)
    (hl : LocalLabel r P) : ∀ x y, N < x → N < y → (P x ↔ P y) := by
  obtain ⟨M,H⟩ := hl
  let a := 3*N+1
  have ha : Rich N a := ⟨a,.refl (by unfold a; omega),by unfold a; omega⟩
  have transfer (x : Nat) (hx : N < x) : P x ↔ P a := by
    let b := M+LocalBound (2*r+2)
    have hx' : b < 2^b*x := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_mul_of_pos_right _ (by omega))
    unfold b at hx'
    obtain ⟨z,hz,ht,he⟩ := ha.copy (r := r) (x := 2^b*x) (by unfold b; omega) M
    exact ((tail_scale hx b).iff_of hp).trans
      ((H _ z (by unfold b; omega) (by omega) he).trans (ht.iff_of hp).symm)
  exact fun x y hx hy => (transfer x hx).trans (transfer y hy).symm

theorem conjecture_iff_local (r : Nat) :
    Conjecture ↔ LocalLabel r (fun x => Reaches x 1) := by
  constructor
  · intro h
    exact ⟨1,fun x y hx hy _ => iff_of_true (h x hx) (h y hy)⟩
  · intro hl x hx
    have hp : TailInvariant 0 (fun y => Reaches y 1) :=
      fun y hy _ => reaches_one_invariant y hy
    exact (local_cut_constant hp hl 1 x (by decide) hx).mp .refl

end Collatz
