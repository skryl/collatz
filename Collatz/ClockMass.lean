import Collatz.ClockFace
import Collatz.LossFloor

/-!
# Each phase occupies a positive fraction of every fixed relative cell

The single input on component sizes is positive lower density of the
component of 1. One of x, 2x and 4x realizes any prescribed phase of
x's component when x reaches 1. The powers of eight preserve that
phase and powers of six approximately preserve it.
-/
namespace Collatz

theorem phase_cover {x : Nat} (h : Linked 1 x) (j : Nat) :
    Phase j x ∨ Phase (j+1) x ∨ Phase (j+2) x := by
  obtain ⟨i,hi⟩ := (phase_iff h.pos.2).mpr ((linked_one_iff h.pos.2).mp h.symm)
  rcases (show i%3=j%3 ∨ i%3=(j+1)%3 ∨ i%3=(j+2)%3 by omega) with e|e|e
  · exact .inl ((phase_period e x).mp hi)
  · exact .inr (.inl ((phase_period e x).mp hi))
  · exact .inr (.inr ((phase_period e x).mp hi))

theorem phase_tally (j n : Nat) : tally (Phase (j+1)) 0 n ≤ tally (Phase j) 0 (2*n) :=
  Nat.le_trans (tally_subset (fun a h => (phase_at_double j a).mpr h) _ _) (tally_even_le _ n)

theorem phase_lower (hd : LowerDensity (Linked 1)) (j : Nat) : LowerDensity (Phase j) := by
  obtain ⟨d,N,hd,hN⟩ := hd
  refine ⟨24*d,4*(N+1),by omega,fun X hx => ?_⟩
  let n := X/4
  have hn : N≤n ∧ 0<n ∧ 4*n≤X ∧ X<4*n+4 := by unfold n; omega
  have ha := tally_either (fun a (h : Linked 1 a) => phase_cover h j) 0 n
  have hb := tally_either (P := fun i => Phase (j+1) i ∨ Phase (j+2) i)
    (Q := Phase (j+1)) (R := Phase (j+2)) (fun _ e => e) 0 n
  have h₁ : tally (Phase (j+2)) 0 n ≤ tally (Phase (j+1)) 0 (2*n) := phase_tally (j+1) n
  have h₂ := phase_tally j (2*n)
  have h₃ := tally_mono (Phase (j+1)) 0 (show n≤2*n by omega)
  have h₄ := tally_mono (Phase j) 0 (show 2*(2*n)≤X by omega)
  have h₅ := tally_mono (Phase j) 0 (show n≤X by omega)
  have ht : tally (Linked 1) 0 n ≤ 3*tally (Phase j) 0 X := by omega
  have hf := Nat.le_trans (hN _ hn.1) (Nat.mul_le_mul_left d ht)
  rw [Nat.mul_left_comm d] at hf
  rw [Nat.mul_assoc]
  omega

private theorem lower_tile {P V : Nat → Prop} {b : Nat}
    (hg : ∀ i, Changes P i → V i) (hf : ∀ a, P a → P (b*a)) (a : Nat) :
    b*tally P a 1 ≤ tally P (b*a) b + b*tally V (b*a) b := by
  have ht := tally_le P a 1
  by_cases hv : tally V (b*a) b=0
  · have h : tally (Changes P) (b*a) b=0 := by
      have := tally_subset hg (b*a) b
      omega
    rw [tally_one]
    by_cases ha : P a
    · rw [ite_eq_left ha,Nat.mul_one,tally_full (fun i hi => (constant_color h
        (Nat.le_of_lt hi)).mpr (hf _ ha))]
      omega
    · rw [ite_eq_right ha,Nat.mul_zero]
      omega
  · exact Nat.le_trans (Nat.mul_le_mul_left b (by omega : tally P a 1≤tally V (b*a) b))
      (Nat.le_add_left _ _)

theorem lower_tiles {P V : Nat → Prop} {b : Nat}
    (hg : ∀ i, Changes P i → V i) (hf : ∀ a, P a → P (b*a)) (n : Nat) :
    b*tally P 0 n ≤ tally P 0 (b*n) + b*tally V 0 (b*n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have ht := lower_tile hg hf n
    rw [tally_add P 0 n 1,Nat.mul_add b,Nat.mul_succ b n,tally_add P 0 (b*n),
      tally_add V 0 (b*n),Nat.zero_add,Nat.zero_add,Nat.mul_add b]
    omega

theorem phase_cells (hd : LowerDensity (Linked 1)) (j : Nat) :
    RelativeCells (Phase j) := by
  have hv : ∀ n, Changes (Phase j) n → ClockBreak n := fun _ h => ⟨j,h⟩
  have lower (i : Nat) (hi : 3 ∣ i) : ∃ C, ∀ n,
      2^i*tally (Phase j) 0 n ≤ tally (Phase j) 0 (2^i*n)+C*tally ClockBreak 0 (2^i*n) :=
    ⟨2^i,lower_tiles hv (fun _ e => (phase_eight hi j _).mpr e)⟩
  have upper := upper_sixes_with hv (fun a h => (phase_six j a h).mp)
  obtain ⟨d,hd',h⟩ := uniform_intervals_with (by decide : 0<3) lower upper
    break_sparse.sparse (phase_lower hd j)
  obtain ⟨e,M,_,he⟩ := phase_lower hd j
  refine ⟨d+e,by omega,fun a => ?_⟩
  by_cases hz : a=0
  · subst a
    refine ⟨M,fun L hl => ?_⟩
    rw [Nat.zero_mul]
    exact Nat.le_trans (he _ hl) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  obtain ⟨N,hN⟩ := h a (by omega)
  exact ⟨N,fun L hl => Nat.le_trans (hN _ hl) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

theorem RelativeCells.dyadic {P : Nat → Prop} (h : RelativeCells P) : CellDensity P := by
  obtain ⟨d,hd,hg⟩ := h
  refine ⟨d,hd,fun a => ?_⟩
  obtain ⟨M,H⟩ := hg a
  refine ⟨M,fun k hk => ?_⟩
  rw [Nat.mul_comm (2^k) a]
  exact H _ (Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self))

end Collatz
