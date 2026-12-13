import Collatz.EvenClocks

/-!
# An even-start test for agreement of actual hyperedges

Test whether the two edges indexed by n and n+1 ever agree
under simultaneous edge advancement. A fixed power saving in
the exceptional count is sufficient. The final statement uses
only bounded, executable counts for its arithmetic test.
-/
namespace Collatz

def EdgeMiss (n : Nat) : Prop := 0<n ∧ n%2=0 ∧ ¬ SameFace n (n+1)

theorem EdgeMiss.never {n : Nat} (h : EdgeMiss n) : EvenNever n :=
  ⟨h.1,h.2.1,fun e => h.2.2 ((sameFace_iff _ _).mpr (.inl e))⟩

theorem edge_empty (h : Conjecture) (n : Nat) : ¬ EdgeMiss n :=
  fun e => e.2.2 ((sameFace_iff _ _).mpr (.inr ⟨h _ e.1,h _ (by omega)⟩))

theorem edge_copies : CopiedColor Home Home EdgeMiss := by
  refine ⟨home_invariant,fun _ e => e,fun _ e _ => e,?_⟩
  intro n h
  have hl := home_invariant.double n
  refine ⟨hl,Iff.trans ?_ hl⟩
  by_cases hn : n=0
  · subst n
    exact iff_of_true (.inr .refl) (.inl rfl)
  have e : SameFace (2*n) (2*n+1) :=
    Classical.byContradiction (fun g => h ⟨by omega,by omega,g⟩)
  exact ((e.linked (by omega) (by omega)).iff_of_invariant home_invariant).symm

theorem edge_rate (hd : DenseComponents) {p : Nat} (hp : 4≤p) :
    Conjecture ↔ LogSaving p EdgeMiss := by
  constructor
  · exact fun h => logSaving_empty (edge_empty h) _
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    exact edge_copies.no_saving (hd.side home_invariant (by decide : 0<1) (.inr .refl))
      (hd.side home_invariant.compl hx (fun e => hn (e.resolve_left (Nat.ne_of_gt hx)))) hp h

theorem edge_harmonic (hd : DenseComponents) :
    Conjecture ↔ HarmonicFinite EdgeMiss := by
  constructor
  · exact fun h => harmonic_at_zero (fun _ _ => edge_empty h _)
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    exact edge_copies.copies.diverges
      (hd.color home_invariant (by decide : 0<1) (.inr .refl))
      (hd.color home_invariant.compl hx (fun e => hn (e.resolve_left (Nat.ne_of_gt hx)))) h

def LateFace (t n : Nat) : Prop := 0<n ∧ n%2=0 ∧ face t n≠face t (n+1)

theorem EdgeMiss.late {n : Nat} (h : EdgeMiss n) (t : Nat) : LateFace t n :=
  ⟨h.1,h.2.1,fun e => h.2.2 ⟨t,e⟩⟩

theorem LateFace.earlier {s t n : Nat} (h : LateFace t n) (hst : s≤t) : LateFace s n :=
  ⟨h.1,h.2.1,fun e => h.2.2 (face_persist e hst)⟩

theorem LateFace.separate {t n : Nat} (h : LateFace t n) : Separate t 1 n :=
  fun e => h.2.2 (congrArg edgeIndex e)

theorem late_upper : ∃ C : Nat, ∀ H : Nat, 0<H → ∀ t, 2*(H*H)≤t →
    CountBound (LateFace t) H C (2^(H*H)) := by
  obtain ⟨C,hC⟩ := pair_square
  refine ⟨2*(C+1),fun H hH t ht => count_tiles (Nat.two_pow_pos _) (fun a => ?_)⟩
  rw [Nat.mul_comm (C+1)]
  apply Nat.le_trans _ (hC H hH 1 a)
  exact Nat.mul_le_mul_left _ (tally_subset (fun n e => (e.earlier ht).separate) _ _)

theorem edge_upper : ∃ C : Nat, ∀ H : Nat, 0<H → CountBound EdgeMiss H C (2^(H*H)) := by
  obtain ⟨C,hC⟩ := never_upper
  exact ⟨C,fun H hH => (hC H hH).mono (fun _ e => e.never.2.2)⟩

/-- For every fixed cutoff the eventual number of misses is attained.
No computable bound for the stabilization time is used. -/
theorem edge_stabilizes (X : Nat) : ∃ t, ∀ n, n<X → (LateFace t n ↔ EdgeMiss n) := by
  induction X with
  | zero => exact ⟨0,fun _ h => by omega⟩
  | succ X ih =>
    obtain ⟨s,hs⟩ := ih
    have hex : ∃ t, LateFace t X → EdgeMiss X := by
      by_cases h : SameFace X (X+1)
      · obtain ⟨t,e⟩ := h
        exact ⟨t,fun g => False.elim (g.2.2 e)⟩
      · exact ⟨0,fun g => ⟨g.1,g.2.1,h⟩⟩
    obtain ⟨t,ht⟩ := hex
    refine ⟨s+t,fun n hn => ⟨fun e => ?_,fun g => g.late _⟩⟩
    by_cases h : n=X
    · subst n
      exact ht (e.earlier (by omega))
    · exact (hs _ (by omega)).mp (e.earlier (by omega))

def finiteMiss (t : Nat) : Nat → Nat
  | 0 => 0
  | X+1 => finiteMiss t X + if 0<X ∧ X%2=0 ∧ face t X≠face t (X+1) then 1 else 0

theorem finiteMiss_eq (t X : Nat) : finiteMiss t X=tally (LateFace t) 0 X := by
  induction X with
  | zero => simp [tally,finiteMiss]
  | succ X ih =>
    rw [finiteMiss,ih,tally_add _ 0 X 1,tally_one,Nat.zero_add]
    simp only [LateFace]
    split <;> rename_i h <;> simp [h]

theorem finiteMiss_min (X : Nat) :
    (∀ t, tally EdgeMiss 0 X ≤ finiteMiss t X) ∧ ∃ t, finiteMiss t X=tally EdgeMiss 0 X := by
  have hl (t) : tally EdgeMiss 0 X ≤ finiteMiss t X := by
    rw [finiteMiss_eq]
    exact tally_subset (fun _ h => h.late _) _ _
  obtain ⟨t,ht⟩ := edge_stabilizes X
  refine ⟨hl,t,Nat.le_antisymm ?_ (hl t)⟩
  rw [finiteMiss_eq]
  obtain ⟨xs,hn,he,hx⟩ := tally_list (LateFace t) 0 X
  rw [← he]
  exact list_le_tally hn (fun n h => ⟨(hx n h).1,(hx n h).2.1,
    (ht _ (by have := (hx n h).2.1; omega)).mp (hx n h).2.2⟩)

/-- The remaining upper bound is a family of finite counting problems.
The time can depend on both parameters. -/
theorem finite_edge_criterion (hd : DenseComponents) {p : Nat} (hp : 4≤p) :
    Conjecture ↔ ∃ C M : Nat, ∀ u : Nat, M≤u → ∀ X, 2^(u^(2*p))≤X →
      ∃ t, u^(p+4)*finiteMiss t X≤C*X := by
  rw [edge_rate hd hp]
  constructor
  · rintro ⟨C,M,h⟩
    refine ⟨C,M,fun u hu X hx => ?_⟩
    obtain ⟨t,e⟩ := (finiteMiss_min X).2
    exact ⟨t,by rw [e]; exact h u hu X hx⟩
  · rintro ⟨C,M,h⟩
    refine ⟨C,M,fun u hu X hx => ?_⟩
    obtain ⟨t,e⟩ := h u hu X hx
    exact Nat.le_trans (Nat.mul_le_mul_left _ ((finiteMiss_min X).1 t)) e

end Collatz
