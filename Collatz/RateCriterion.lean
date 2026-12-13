import Collatz.Iteration
import Collatz.LossFloor
import Collatz.RankFrequency

/-!
# The critical logarithmic exponent for the three-label rank test

The unconditional upper bound has exponent 1/2. Assuming positive
lower density of every component, a bound with exponent 1/2 + 2/p
for any fixed integer p ≥ 4 is equivalent to global connectivity.
-/
namespace Collatz

theorem LogSaving.subset {p : Nat} {P Q : Nat → Prop} (h : LogSaving p Q)
    (i : ∀ n, P n → Q n) : LogSaving p P := by
  obtain ⟨C,N,hC⟩ := h
  exact ⟨C,N,fun u hu => (hC u hu).mono i⟩

theorem logSaving_empty {P : Nat → Prop} (h : ∀ n, ¬ P n) (p : Nat) : LogSaving p P := by
  refine ⟨0,0,fun u _ X _ => ?_⟩
  rw [tally_zero (P := P) (fun _ _ => h _),Nat.mul_zero,Nat.zero_mul]
  exact Nat.le_refl _

theorem no_growth {P : Nat → Prop} (h : CellDensity P) (g : RelativeCells (fun n => ¬ P n))
    {p D M : Nat} : ¬ CanGrow P p D M := by
  rintro hg
  obtain ⟨d,_,hd⟩ := h
  obtain ⟨e,he⟩ := g.loss_floor
  obtain ⟨L,hL⟩ := hg.small_loss (d*e+1)
  obtain ⟨K,hK⟩ := hd 0
  let N := 2^(K+L)
  have hn : 0<N := Nat.two_pow_pos _
  have h₁ : N≤d*tally P 0 N := by simpa [N] using hK (K+L) (by omega)
  obtain ⟨T,hT⟩ := he N
  have hl : L≤N := Nat.le_trans (by omega : L≤K+L) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨X,hx,hX⟩ := hL N hl (T+1)
  have h₂ := Nat.le_trans (Nat.mul_le_mul_right X h₁)
    (show d*tally P 0 N*X ≤ d*e*loss P N X by
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hT X (by omega)))
  have h₃ : 0<N*X := Nat.mul_pos hn (by omega)
  rw [Nat.succ_mul] at hX
  have hzero : loss P N X=0 := by omega
  rw [hzero,Nat.mul_zero] at h₂
  omega

theorem CopiedColor.no_saving {S P E : Nat → Prop} (hc : CopiedColor S P E)
    (h : LowerDensity S) (g : LowerDensity (fun n => ¬ S n)) {p : Nat} (hp : 4≤p) :
    ¬ LogSaving p E := by
  intro he
  obtain ⟨_,_,hg⟩ := hc.growth hp he
  have h₁ : CellDensity P := (hc.inv.cells h).transfer
    ((sparse_switches hc.inv).subset (fun n e hf => e.2 (hc.pair n e.1 (hf.mp e.1))))
  have h₂ : RelativeCells (fun n => ¬ P n) :=
    (hc.inv.compl.relative_cells g).mono (fun n hn e => hn (hc.inner n e))
  exact no_growth h₁ h₂ hg

theorem DenseComponents.side (hd : DenseComponents) {S : Nat → Prop} (hs : Invariant S)
    {n : Nat} (hn : 0<n) (h : S n) : LowerDensity S :=
  (hd _ hn).mono (fun _ e => (e.iff_of_invariant hs).mp h)

theorem switch_rate (hd : DenseComponents) {S : Nat → Prop} (hs : Invariant S)
    {x y : Nat} (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬ S y)
    {p : Nat} (hp : 4≤p) : ¬ LogSaving p (Changes S) := by
  have h : CopiedColor S S (Changes S) := by
    refine ⟨hs,fun _ e => e,fun _ e _ => e,?_⟩
    intro n hn
    have he : S (2*n) ↔ S (2*n+1) := Classical.byContradiction hn
    exact ⟨hs.double _,he.symm.trans (hs.double _)⟩
  exact h.no_saving (hd.side hs hx h₁) (hd.side hs.compl hy h₂) hp

theorem OtherBasin.no_saving {x : Nat} (h : OtherBasin x) (hd : DenseComponents)
    {p : Nat} (hp : 4≤p) : ¬ LogSaving p (EvenStart 1) := by
  obtain ⟨_,hx,_⟩ := h.1
  have hc : CopiedColor OtherBasin BasinPair (EvenStart 1) :=
    ⟨basin_invariant,fun _ he => he.1,fun _ e g => ⟨e,g⟩,basin_pair_copies⟩
  exact hc.no_saving (hd.side basin_invariant hx.pos.1 h)
    (hd.side basin_invariant.compl (by decide : 0<1) (fun e => e.2 .refl)) hp

theorem rank_three_no_saving (hd : DenseComponents) (ho : ∀ x, ¬ OtherBasin x)
    {x : Nat} (hx : 0<x) (hn : ¬ Reaches x 1) {p : Nat} (hp : 4≤p) :
    ¬ LogSaving p (EvenStart 3) := by
  have hc : CopiedColor Home Home (EvenStart 3) :=
    ⟨home_invariant,fun _ e => e,fun _ e _ => e,home_copies ho⟩
  exact hc.no_saving (hd.side home_invariant (by decide : 0<1) (.inr .refl))
    (hd.side home_invariant.compl hx (fun h => hn (h.resolve_left (Nat.ne_of_gt hx)))) hp

theorem parity_empty (h : Conjecture) (n : Nat) : ¬ ParityTest n := by
  rintro ⟨_,r,hr,ho⟩
  have hn := hr.start_pos
  have he := hr.unique (conjecture_iff_rank_two.mp h n (n+1) (n+2) hn
    (by omega) (by omega) (by omega) (by omega) (by omega))
  omega

theorem rate_criterion (hd : DenseComponents) {p : Nat} (hp : 4≤p) :
    Conjecture ↔ LogSaving p ParityTest := by
  constructor
  · exact fun h => logSaving_empty (parity_empty h) _
  · intro h x hx
    have ho : ∀ n, ¬ OtherBasin n :=
      fun _ e => e.no_saving hd hp (h.subset (fun _ a => ⟨a.1,1,a.2,rfl⟩))
    exact Classical.byContradiction (fun hn => rank_three_no_saving hd ho hx hn hp
      (h.subset (fun _ a => ⟨a.1,3,a.2,rfl⟩)))

theorem parity_upper :
    ∃ C : Nat, ∀ H : Nat, 0<H → CountBound ParityTest H C (2^(H*H)) := by
  obtain ⟨C,hC⟩ := odd_rank_square
  refine ⟨2*C,fun H hH => ?_⟩
  exact (count_tiles (Nat.two_pow_pos _) (hC H hH)).mono (fun _ h => h.2)

/-- The prefix exponents cannot be improved by a fixed amount in
a disconnected hypergraph. The violating prefixes are unbounded. -/
theorem parity_peaks (hd : DenseComponents) (h : ¬ Conjecture) {p : Nat} (hp : 4≤p)
    (C M : Nat) : ∃ u X, M≤u ∧ 2^(u^(2*p))≤X ∧ C*X < u^(p+4)*tally ParityTest 0 X := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply (rate_criterion hd hp).mpr
  exact ⟨C,M,fun u hu X hx => Nat.le_of_not_gt fun e => hn ⟨u,X,hu,hx,e⟩⟩

end Collatz
