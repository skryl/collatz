import Collatz.Overlap
import Collatz.Tail

/-!
# How many vertices per edge?

Compare the first k consecutive positions as an unordered edge. Lengths
0 and 1 give only singleton components. All k ≥ 2 give the same components,
even after retaining just the edges above a cutoff. Length three is the
only choice with distinct entries everywhere and two common vertices for
successive windows.
-/

namespace Collatz

def Segment (k n x : Nat) : Prop := ∃ i, i < k ∧ x = steps i n

def Intact (N k n : Nat) : Prop := ∀ x, Segment k n x → N < x

inductive SegmentLinked (N k : Nat) : Nat → Nat → Prop where
  | refl {x : Nat} (hx : N < x) : SegmentLinked N k x x
  | edge {n x y : Nat} (hn : Intact N k n) (hx : Segment k n x) (hy : Segment k n y) :
      SegmentLinked N k x y
  | trans {x y z : Nat} (h : SegmentLinked N k x y) (g : SegmentLinked N k y z) :
      SegmentLinked N k x z

theorem segment_two {n x : Nat} : Segment 2 n x ↔ x=n ∨ x=step n := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩

theorem segment_three {n x : Nat} : Segment 3 n x ↔ Member n x := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩

theorem segment_trivial {N k x y : Nat} (hk : k < 2) :
    SegmentLinked N k x y ↔ N < x ∧ x = y := by
  constructor
  · intro h
    induction h with
    | refl hx => exact ⟨hx,rfl⟩
    | edge hn hx hy =>
      refine ⟨hn _ hx,?_⟩
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,rfl⟩ := hy
      rw [show i = j by omega]
    | trans _ _ ih jh => exact ⟨ih.1,ih.2.trans jh.2⟩
  · rintro ⟨hx,rfl⟩
    exact .refl hx

private theorem segment_tail {N k n x : Nat} (hn : Intact N k n) (hx : Segment k n x) :
    Tail N n x := by
  obtain ⟨i,hi,rfl⟩ := hx
  induction i with
  | zero => exact .refl (hn _ ⟨0,hi,rfl⟩)
  | succ i ih =>
    have h := ih (by omega)
    exact h.trans (tail_step h.above.2 (hn _ ⟨i+1,hi,rfl⟩))

/-- Extend a surviving window on the left by prepending a double. -/
private theorem extend_segment {N k n : Nat} (hn : Intact N k n) (hp : N < n) :
    Intact N (k+1) (2*n) ∧ ∀ x, Segment k n x → Segment (k+1) (2*n) x := by
  have shift (i : Nat) : steps (i+1) (2*n) = steps i n := by
    rw [Nat.add_comm, steps_add, show steps 1 (2*n) = n from step_double n]
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    cases i with
    | zero => change N < 2*n; omega
    | succ i => rw [shift]; exact hn _ ⟨i,by omega,rfl⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨i+1,by omega,(shift _).symm⟩

private theorem segment_step {N k n : Nat} (hk : 2 ≤ k) (hn : N < n) (hs : N < step n) :
    SegmentLinked N k n (step n) := by
  have aux (d : Nat) :
      ∃ v, Intact N (2+d) v ∧ Segment (2+d) v n ∧ Segment (2+d) v (step n) := by
    induction d with
    | zero =>
      refine ⟨n,?_,segment_two.mpr (.inl rfl),segment_two.mpr (.inr rfl)⟩
      intro x hx
      rcases segment_two.mp hx with rfl | rfl
      · exact hn
      · exact hs
    | succ d ih =>
      obtain ⟨v,hv,h₁,h₂⟩ := ih
      obtain ⟨hi,h⟩ := extend_segment hv (hv _ ⟨0,by omega,rfl⟩)
      exact ⟨2*v,hi,h _ h₁,h _ h₂⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨_,hv,h₁,h₂⟩ := aux d
  exact .edge hv h₁ h₂

theorem SegmentLinked.symm {N k x y : Nat} (h : SegmentLinked N k x y) :
    SegmentLinked N k y x := by
  induction h with
  | refl hx => exact .refl hx
  | edge hn hx hy => exact .edge hn hy hx
  | trans _ _ ih jh => exact jh.trans ih

/-- All lengths at least two give exactly the same surviving components. -/
theorem segment_iff_tail {N k x y : Nat} (hk : 2 ≤ k) :
    SegmentLinked N k x y ↔ Tail N x y := by
  constructor
  · intro h
    induction h with
    | refl hx => exact .refl hx
    | edge hn hx hy => exact (segment_tail hn hx).symm.trans (segment_tail hn hy)
    | trans _ _ ih jh => exact ih.trans jh
  · intro h
    have inv : TailInvariant N (SegmentLinked N k x) := by
      intro n hn hs
      have hs' := segment_step hk hn hs
      exact ⟨fun h => h.trans hs',fun h => h.trans hs'.symm⟩
    exact (h.iff_of inv).mp (.refl h.above.1)

theorem segment_iff_linked {k x y : Nat} (hk : 2 ≤ k) :
    SegmentLinked 0 k x y ↔ Linked x y := (segment_iff_tail hk).trans tail_zero_iff

theorem connectivity_length_iff (k : Nat) :
    (∀ x y, SegmentLinked 0 k x y ↔ Linked x y) ↔ 2 ≤ k := by
  refine ⟨?_,fun hk _ _ => segment_iff_linked hk⟩
  intro h
  apply Nat.le_of_not_gt
  intro hk
  have bad := ((segment_trivial hk).mp ((h 1 2).mpr (linked_double (by decide)))).2
  omega

/-- Every length-k list of consecutive positions has k distinct vertices. -/
def UniformLength (k : Nat) : Prop :=
  ∀ n, 0 < n → ∀ i j, i < k → j < k → steps i n = steps j n → i=j

/-- Every two successive windows have at least two distinct common vertices. -/
def DoubleOverlap (k : Nat) : Prop :=
  ∀ n, 0 < n → ∃ x y, x ≠ y ∧ Segment k n x ∧ Segment k n y ∧
    Segment k (step n) x ∧ Segment k (step n) y

theorem uniform_length_iff (k : Nat) : UniformLength k ↔ k ≤ 3 := by
  constructor
  · intro h
    by_cases hk : k ≤ 3
    · exact hk
    have := h 1 (by decide) 0 3 (by omega) (by omega) rfl
    omega
  · intro hk n hn i j hi hj he
    obtain ⟨h₁,h₂,h₃⟩ := three_uniform hn
    have aux (u : Nat) (hu : u < k) :
        u=0 ∧ steps u n=n ∨ u=1 ∧ steps u n=step n ∨ u=2 ∧ steps u n=step (step n) := by
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inr (.inr ⟨rfl,rfl⟩)
    have := aux i hi
    have := aux j hj
    grind

theorem double_overlap_iff (k : Nat) : DoubleOverlap k ↔ 3 ≤ k := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hk
    obtain ⟨x,y,hne,hx,hy,hx',hy'⟩ := h 1 (by decide)
    have narrow {n z : Nat} (h : Segment k n z) : z=n ∨ z=step n := by
      obtain ⟨i,hi,he⟩ := h
      exact segment_two.mp ⟨i,by omega,he⟩
    have uniq {z : Nat} (h : Segment k 1 z) (h' : Segment k (step 1) z) : z=step 1 := by
      have := narrow h
      have := narrow h'
      have := three_uniform (n := 1) (by decide)
      grind
    exact hne ((uniq hx hx').trans (uniq hy hy').symm)
  · intro hk n hn
    exact ⟨step n,step (step n),(three_uniform hn).2.2,⟨1,by omega,rfl⟩,⟨2,by omega,rfl⟩,
      ⟨0,by omega,rfl⟩,⟨1,by omega,rfl⟩⟩

/-- Three is uniquely optimal for these two conditions together. -/
theorem optimal_length_iff (k : Nat) : UniformLength k ∧ DoubleOverlap k ↔ k = 3 := by
  rw [uniform_length_iff,double_overlap_iff]
  omega

end Collatz
