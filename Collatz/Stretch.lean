import Collatz.CopyRate

/-!
# Resampling integer intervals

Replacing each sample by k copies multiplies the count by k. For
a rational contraction n ↦ floor(A n/B), thicken each sample by A
to compare with a count in which each image occurs B times.
-/
namespace Collatz

open scoped Classical

theorem tally_full {P : Nat → Prop} {a n : Nat} (h : ∀ i, i<n → P (a+i)) :
    tally P a n=n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_add P a n 1,ih (fun i hi => h i (by omega)),tally_one,ite_eq_left (h _ (by omega))]

theorem div_in_tile {k i : Nat} (n : Nat) (hi : i<k) : (n*k+i)/k=n := by
  have hk : 0<k := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hk,Nat.succ_mul n]
    omega
  · rw [Nat.le_div_iff_mul_le hk]
    omega

theorem tally_stretch (P : Nat → Prop) (k n : Nat) :
    tally (fun i => P (i/k)) 0 (n*k) = tally P 0 n * k := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.succ_mul n,tally_add _ 0 (n*k),tally_add P 0 n 1,Nat.zero_add,Nat.zero_add,ih,
      tally_one,Nat.add_mul]
    by_cases h : P n
    · rw [ite_eq_left h,Nat.one_mul]
      exact congrArg _ (tally_full (fun _ hi => (div_in_tile _ hi).symm ▸ h))
    · rw [ite_eq_right h,Nat.zero_mul]
      congr 1
      apply tally_zero
      intro i hi
      rw [div_in_tile n hi]
      exact h

theorem tally_inside {P Q : Nat → Prop} {a n : Nat}
    (h : ∀ x, a≤x → x<a+n → P x → Q x) : tally P a n ≤ tally Q a n := by
  obtain ⟨xs,hn,hx,H⟩ := tally_list P a n
  rw [← hx]
  apply list_le_tally hn
  intro x hx
  obtain ⟨hl,hu,hp⟩ := H x hx
  exact ⟨hl,hu,h x hl hu hp⟩

private theorem tile_shift {A B : Nat} (ha : 0<A) (hab : A≤B) (i : Nat) :
    i/B = (A*(i/A))/B ∨ i/B = (A*(i/A))/B+1 := by
  have hb : 0<B := by omega
  have hl : (A*(i/A))/B ≤ i/B := Nat.div_le_div_right (Nat.mul_div_le i A)
  have hi : i<A*(i/A)+B := by
    have := Nat.mod_add_div i A
    have := Nat.mod_lt i ha
    omega
  have hu : i/B≤(A*(i/A)+B)/B := Nat.div_le_div_right (Nat.le_of_lt hi)
  rw [Nat.add_div_right _ hb] at hu
  omega

private def Previous (P : Nat → Prop) (n : Nat) : Prop := 0<n ∧ P (n-1)

private theorem previous_count (P : Nat → Prop) (n : Nat) :
    tally (Previous P) 0 n ≤ tally P 0 n := by
  cases n with
  | zero => simp [tally]
  | succ n =>
    rw [Nat.add_comm n 1,tally_add _ 0 1 n,tally_one,Nat.zero_add]
    simp only [Previous,Nat.lt_irrefl,false_and,ite_false,Nat.zero_add]
    have he : tally (fun i => 0<i ∧ P (i-1)) 1 n=tally P 0 n := by
      rw [← Nat.zero_add 1, ← tally_shift]
      simp
    change tally (Previous P) 1 n = _ at he
    rw [he,Nat.add_comm 1]
    exact tally_mono _ _ (by omega)

theorem tally_contract (P : Nat → Prop) {A B X Z : Nat} (ha : 0<A) (hab : A≤B)
    (hz : X*A ≤ Z*B) :
    tally (fun n => P (A*n/B)) 0 X * A ≤ 2*tally P 0 Z * B := by
  rw [← tally_stretch]
  have h (i : Nat) (hi : P (A*(i/A)/B)) : P (i/B) ∨ Previous P (i/B) := by
    rcases tile_shift ha hab i with e|e
    · exact .inl (e.symm ▸ hi)
    · right
      rw [e]
      exact ⟨Nat.succ_pos _,by simpa using hi⟩
  apply Nat.le_trans (tally_subset h _ _)
  apply Nat.le_trans (tally_mono _ _ hz)
  change tally (fun i => (fun n => P n ∨ Previous P n) (i/B)) 0 (Z*B) ≤ _
  rw [tally_stretch (fun n => P n ∨ Previous P n) B Z]
  apply Nat.mul_le_mul_right
  have he := tally_either (P := fun n => P n ∨ Previous P n) (Q := P) (R := Previous P)
    (fun _ e => e) 0 Z
  have := previous_count P Z
  omega

end Collatz
