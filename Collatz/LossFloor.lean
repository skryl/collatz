import Collatz.ScaleGrid
import Collatz.EvenStarts

/-!
# A lower bound on the loss against a fixed coloring

On each fixed cell of the initial grid the complement takes up a
uniformly positive fraction of all sufficiently fine subdivisions.
Sum over the finitely many true cells. The threshold can depend on
the initial grid, but the positive proportion is independent of it.
-/
namespace Collatz

def RelativeCells (P : Nat → Prop) : Prop :=
  ∃ d : Nat, 0<d ∧ ∀ a : Nat, ∃ M, ∀ L, M≤L → L≤d*tally P (a*L) L

theorem Invariant.relative_cells {P : Nat → Prop}
    (h : Invariant P) (hp : LowerDensity P) : RelativeCells P := by
  obtain ⟨d,hd,hg⟩ := uniform_intervals h (sparse_switches h).sparse hp
  obtain ⟨e,M,_,he⟩ := hp
  refine ⟨d+e,by omega,fun a => ?_⟩
  by_cases hz : a=0
  · subst a
    refine ⟨M,fun L hl => ?_⟩
    rw [Nat.zero_mul]
    exact Nat.le_trans (he _ hl) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  obtain ⟨N,hN⟩ := hg a (by omega)
  exact ⟨N,fun L hl => Nat.le_trans (hN _ hl) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

theorem RelativeCells.mono {P Q : Nat → Prop} (h : RelativeCells P)
    (hi : ∀ x, P x → Q x) : RelativeCells Q := by
  obtain ⟨d,hd,hg⟩ := h
  refine ⟨d,hd,fun a => ?_⟩
  obtain ⟨M,H⟩ := hg a
  exact ⟨M,fun L hl => Nat.le_trans (H _ hl) (Nat.mul_le_mul_left _ (tally_subset hi _ _))⟩

theorem tally_stretch_interval (P : Nat → Prop) (a m N : Nat) :
    tally (fun i => P (i/N)) (a*N) (m*N)=tally P a m * N := by
  have h := tally_stretch P N (a+m)
  rw [Nat.add_mul,tally_add,tally_stretch,tally_add P 0 a,Nat.add_mul,Nat.zero_add,Nat.zero_add] at h
  omega

theorem tally_to_right (P : Nat → Prop) {x y a b : Nat} (h : x≤y) (e : x+a≤y+b) :
    tally P x a ≤ (y-x)+tally P y b := by
  have he := tally_mono P x (show a≤(y-x)+b by omega)
  rw [tally_add,Nat.add_sub_of_le h] at he
  exact Nat.le_trans he (Nat.add_le_add_right (tally_le _ _ _) _)

private theorem rounded_cell (P : Nat → Prop) {d N X m a : Nat} (hn : 0<N) (ha : a<N)
    (he : m=X/N) (hm : 2*d*N+1 ≤ m) (hh : m ≤ d*tally P (a*m) m) :
    X ≤ 4*d*tally (fun i => P (i/N)) (a*X) X := by
  have hl := div_bounds (i := X) hn
  rw [← he,Nat.succ_mul m] at hl
  have ho : a*m*N≤a*X := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hl.1
  have ho' : a*X≤a*m*N+N*N := by
    have h := Nat.mul_le_mul_left a (Nat.le_of_lt hl.2)
    rw [Nat.mul_add,← Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt ha)) _)
  have ht := tally_to_right (fun i => P (i/N)) ho
    (show a*m*N+m*N≤a*X+X by omega)
  rw [tally_stretch_interval] at ht
  have hf := Nat.le_trans (Nat.mul_le_mul_right N hh)
    (show d*tally P (a*m) m*N ≤ d*(N*N+tally (fun i => P (i/N)) (a*X) X) by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left d (by omega))
  have hg := Nat.mul_le_mul_right N hm
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 d N,Nat.mul_assoc 2,Nat.mul_assoc d N] at hg
  rw [Nat.mul_add] at hf
  rw [Nat.mul_assoc]
  omega

theorem RelativeCells.grid {P : Nat → Prop} (h : RelativeCells P) :
    ∃ d, ∀ N a : Nat, a<N → ∃ L, ∀ X, L≤X →
      X ≤ d*tally (fun i => P (i/N)) (a*X) X := by
  obtain ⟨d,_,hd⟩ := h
  refine ⟨4*d,fun N a ha => ?_⟩
  obtain ⟨M,hM⟩ := hd a
  refine ⟨(M+2*d*N+1)*N,fun X hx => ?_⟩
  have hn : 0<N := by omega
  have := (Nat.le_div_iff_mul_le hn).mpr hx
  exact rounded_cell P hn ha rfl (by omega) (hM _ (by omega))

private theorem loss_piece {P : Nat → Prop} {a X N d : Nat}
    (h : X ≤ d*tally (fun i => ¬ P (i/N)) (a*X) X) :
    tally P a 1 * X ≤ d*tally (fun i => P (i/X) ∧ ¬ P (i/N)) (a*X) X := by
  rw [tally_one]
  by_cases hp : P a
  · rw [ite_eq_left hp,Nat.one_mul]
    apply Nat.le_trans h
    apply Nat.mul_le_mul_left
    apply tally_inside
    intro i hi h' he
    have hq : i/X=a := by
      rw [show i=a*X+(i-a*X) by omega]
      exact div_in_tile _ (by omega)
    exact ⟨hq.symm ▸ hp,he⟩
  · rw [ite_eq_right hp,Nat.zero_mul]; exact Nat.zero_le _

theorem RelativeCells.loss_floor {P : Nat → Prop} (h : RelativeCells (fun n => ¬ P n)) :
    ∃ d : Nat, ∀ N, ∃ L, ∀ X, L≤X → tally P 0 N * X ≤ d*loss P N X := by
  obtain ⟨d,hd⟩ := h.grid
  refine ⟨d,fun N => ?_⟩
  have partial_sum (a) (ha : a≤N) : ∃ L, ∀ X, L≤X →
      tally P 0 a * X ≤ d*tally (fun i => P (i/X) ∧ ¬ P (i/N)) 0 (a*X) := by
    induction a with
    | zero => exact ⟨0,by simp [tally]⟩
    | succ a ih =>
      obtain ⟨M,hM⟩ := ih (by omega)
      obtain ⟨L,hL⟩ := hd N a ha
      refine ⟨M+L,fun X hx => ?_⟩
      rw [tally_add P 0 a 1,Nat.add_mul,Nat.succ_mul a,tally_add _ 0 (a*X),
        Nat.zero_add,Nat.zero_add,Nat.mul_add]
      exact Nat.add_le_add (hM _ (by omega)) (loss_piece (P := P) (hL _ (by omega)))
  exact partial_sum N (Nat.le_refl _)

end Collatz
