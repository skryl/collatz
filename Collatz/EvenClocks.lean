import Collatz.Folded

/-!
# The equal-time obstruction survives restriction to even starts

An odd-index disagreement either descends from a disagreement at
half the index, or has a disagreement immediately to its left.
This passes any fixed power saving on the evens to all indices.
-/
namespace Collatz

theorem LogSaving.initial {p : Nat} {P Q : Nat → Prop} (h : LogSaving p Q)
    (hp : 4≤p) (i : ∀ n, 0<n → P n → Q n) : LogSaving p P := by
  obtain ⟨C,M,hC⟩ := h
  refine ⟨1+C,M+4,fun u hu X hx => ?_⟩
  have hq := hC u (by omega) X hx
  have hx₀ := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hx
  obtain ⟨X,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx₀)
  have hh := (size_bounds (by omega : 4≤u) hp (rfl : u^p=u^p)).2.2.1
  rw [Nat.mul_comm 2 p,Nat.pow_mul,Nat.pow_two] at hx
  have hc : tally P 0 (X+1) ≤ 1+tally Q 0 (X+1) := by
    rw [Nat.add_comm X 1,tally_add _ _ 1,tally_add Q _ 1]
    have e : tally P (0+1) X ≤ tally Q (0+1) X := by
      obtain ⟨xs,hn,he,hx⟩ := tally_list P (0+1) X
      rw [← he]
      exact list_le_tally hn (fun n h => ⟨(hx n h).1,(hx n h).2.1,
        i n (hx n h).1 (hx n h).2.2⟩)
    have := tally_le P 0 1
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.le_trans hh hx) hq

theorem LogSaving.variation {p : Nat} {V E : Nat → Prop} (he : LogSaving p E)
    (hp : 4≤p) (h : ∀ n, tally V 0 (2*n) ≤ tally V 0 n + 3*tally E 0 (2*n+2)) :
    LogSaving p V := by
  obtain ⟨C,M,hC⟩ := he
  refine ⟨3^(p+4)*(1+18*C),2*M+8,fun u hu X hx => ?_⟩
  let a := u/2
  have ha : M≤a ∧ 4≤a ∧ u≤3*a ∧ 2*a≤u := by unfold a; omega
  let L := 2^(a^(2*p))
  have hL : 4≤L ∧ a^(p+4)≤L := by
    unfold L
    rw [Nat.mul_comm 2 p,Nat.pow_mul,Nat.pow_two]
    have hh := size_bounds ha.2.1 hp (rfl : a^p=a^p)
    exact ⟨hh.2.1,hh.2.2.1⟩
  have h₁ : L*L≤X := by
    unfold L
    rw [← Nat.pow_add]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) hx
    apply Nat.le_trans _ (Nat.pow_le_pow_left ha.2.2.2 (2*p))
    rw [Nat.mul_pow,← Nat.two_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_le_of_lt (by omega : 1≤2*p) Nat.lt_two_pow_self)
  have h₂ := variation_bound h (hC a ha.1) hL.1 X
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right L hL.2) h₁
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha.2.2.1 (p+4)))
  rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.le_trans h₂ (Nat.add_le_add_right h₃ _)

def EvenNever (n : Nat) : Prop := 0<n ∧ n%2=0 ∧ NeverTogether n

theorem clock_halves (n : Nat) (h : NeverTogether (2*n+1)) :
    NeverTogether n ∨ NeverTogether (2*n) := by
  apply Classical.byContradiction
  intro g
  have a : SameClock n (n+1) := Classical.byContradiction fun e => g (.inl e)
  have b : SameClock (2*n) (2*n+1) := Classical.byContradiction fun e => g (.inr e)
  apply h
  refine b.symm.trans ?_
  rw [show 2*n+1+1=2*(n+1) by omega,← sameClock_shift 1]
  change SameClock (step (2*n)) (step (2*(n+1)))
  rwa [step_double,step_double]

theorem even_clock_obstruction (hd : LowerDensity (Linked 1)) {p : Nat} (hp : 4≤p) :
    ¬ LogSaving p EvenNever := by
  intro h
  let E := fun n => n%2=0 ∧ NeverTogether n
  have he : LogSaving p E := h.initial hp (fun _ hn e => ⟨hn,e⟩)
  apply never_no_saving hd hp
  apply he.variation hp
  intro n
  have e := tally_subset (P := fun i => NeverTogether (2*i+0))
    (Q := fun i => E (2*i)) (fun _ e => ⟨by omega,e⟩) 0 n
  have g := tally_either (P := fun i => NeverTogether (2*i+1))
    (Q := NeverTogether) (R := fun i => E (2*i))
    (fun i hi => (clock_halves i hi).imp_right (fun j => ⟨by omega,j⟩)) 0 n
  have a := tally_even_le E n
  have b := tally_mono E 0 (by omega : 2*n≤2*n+2)
  rw [tally_split]
  omega

theorem even_deadline_obstruction (hd : LowerDensity (Linked 1)) {p : Nat} (hp : 4≤p)
    (deadline : Nat → Nat) :
    ¬ LogSaving p (fun n => 0<n ∧ n%2=0 ∧ Separate (deadline n) 1 n) :=
  fun h => even_clock_obstruction hd hp (h.subset (fun _ e => ⟨e.1,e.2.1,fun g => e.2.2 ⟨_,g⟩⟩))

end Collatz
