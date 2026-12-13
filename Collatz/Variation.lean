import Collatz.Harmonic
import Collatz.Affine

/-!
# Changes of an invariant coloring along the integer line

A block of length two copies its first color except at a change.
A block of length six can be compared with its fourth offset,
6i+4 = T(2i+1). These two observations control the discrepancy of
prefix counts under dilation by powers of two and six.
-/
namespace Collatz

open scoped Classical

def Changes (S : Nat → Prop) (n : Nat) : Prop := ¬ (S n ↔ S (n+1))

theorem changes_compl (S : Nat → Prop) : Changes (fun x => ¬ S x)=Changes S := by
  funext x
  apply propext
  unfold Changes
  exact not_congr ⟨fun h => ⟨fun a => Classical.byContradiction fun e => h.mpr e a,
    fun b => Classical.byContradiction fun e => h.mp e b⟩,not_congr⟩

theorem Invariant.double {S : Nat → Prop} (h : Invariant S) (n : Nat) : S (2*n) ↔ S n := by
  by_cases e : n=0
  · simp [e]
  · simpa only [step_double] using h (2*n) (by omega)

theorem Invariant.compl {S : Nat → Prop} (h : Invariant S) : Invariant (fun x => ¬ S x) :=
  fun _ hx => not_congr (h _ hx)

theorem tally_one (P : Nat → Prop) (a : Nat) : tally P a 1 = if P a then 1 else 0 := by
  by_cases h : P a <;> simp [tally,List.range',h]

theorem constant_color {S : Nat → Prop} {a n : Nat} (h : tally (Changes S) a n=0)
    {i : Nat} (hi : i≤n) : S (a+i) ↔ S a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : S (a+i) ↔ S (a+i+1) := Classical.byContradiction fun e => by
      have hc : [a+i].length ≤ tally (Changes S) a n := by
        apply list_le_tally (by simp)
        intro x hx
        rw [List.mem_singleton] at hx
        subst x
        exact ⟨by omega,by omega,e⟩
      rw [h] at hc
      simp at hc
    exact he.symm.trans (ih (by omega))

private theorem double_one {S : Nat → Prop} (h : Invariant S) (a : Nat) :
    tally S (2*a) 2 ≤ 2*tally S a 1+tally (Changes S) (2*a) 2 ∧
    2*tally S a 1 ≤ tally S (2*a) 2+tally (Changes S) (2*a) 2 := by
  have g := tally_mono (Changes S) (2*a) (by decide : 1≤2)
  rw [tally_one] at g
  rw [tally_add S (2*a) 1 1, tally_one,tally_one,tally_one]
  have he := h.double a
  by_cases ha : S a <;> by_cases hb : S (2*a+1) <;>
    simp [Changes,he,ha,hb] at g ⊢ <;> omega

theorem double_interval {S : Nat → Prop} (h : Invariant S) (a n : Nat) :
    tally S (2*a) (2*n) ≤ 2*tally S a n+tally (Changes S) (2*a) (2*n) ∧
    2*tally S a n ≤ tally S (2*a) (2*n)+tally (Changes S) (2*a) (2*n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have hi := double_one h (a+n)
    rw [Nat.mul_add] at hi
    rw [Nat.mul_succ,tally_add S (2*a),tally_add (Changes S),tally_add S a n 1]
    omega

private theorem six_one {S V : Nat → Prop}
    (hv : ∀ n, Changes S n → V n) (h : ∀ n, ¬ V (2*n) → S (6*n+4) → S n) (a : Nat) :
    tally S (6*a) 6 ≤ 6*tally S a 1 + 6*tally V (6*a) 6 +
      6*tally V (2*a) 2 := by
  have hi := tally_le S (6*a) 6
  by_cases h₆ : tally V (6*a) 6=0
  · by_cases h₂ : tally V (2*a) 2=0
    · by_cases ha : S a
      · rw [tally_one,ite_eq_left ha]
        omega
      have h₆' : tally (Changes S) (6*a) 6=0 := by
        have := tally_subset hv (6*a) 6
        omega
      have h₂' : ¬ V (2*a) := by
        intro he
        have ht := tally_mono V (2*a) (by decide : 1≤2)
        rw [tally_one,ite_eq_left he] at ht
        omega
      have hc : ¬ S (6*a) := fun e => ha (h a h₂'
        ((constant_color h₆' (by decide : 4≤6)).mpr e))
      rw [tally_zero (P := S) (s := 6*a) (n := 6)
        (fun i g e => hc ((constant_color h₆' (Nat.le_of_lt g)).mp e))]
      exact Nat.zero_le _
    · omega
  · omega

theorem six_prefix_with {S V : Nat → Prop}
    (hv : ∀ n, Changes S n → V n) (h : ∀ n, ¬ V (2*n) → S (6*n+4) → S n) (n : Nat) :
    tally S 0 (6*n) ≤ 6*tally S 0 n + 12*tally V 0 (6*n) := by
  have aux : tally S 0 (6*n) ≤ 6*tally S 0 n + 6*tally V 0 (6*n) +
      6*tally V 0 (2*n) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      have he := six_one hv h n
      rw [Nat.mul_succ,Nat.mul_succ 2,tally_add S 0 (6*n),tally_add V 0 (6*n),
        tally_add V 0 (2*n),tally_add S 0 n 1]
      simp only [Nat.zero_add]
      omega
  have := tally_mono V 0 (by omega : 2*n≤6*n)
  omega

theorem Invariant.six_copy {S : Nat → Prop} (h : Invariant S) (a : Nat)
    (hv : ¬ Changes S (2*a)) (he : S (6*a+4)) : S a := by
  have g := h (2*a+1) (by omega)
  rw [step_odd,show 3*(2*a+1)+1=6*a+4 by omega] at g
  have hi : S (2*a) ↔ S (2*a+1) := Classical.byContradiction hv
  exact (h.double a).mp (hi.mpr (g.mpr he))

theorem six_prefix {S : Nat → Prop} (h : Invariant S) (n : Nat) :
    tally S 0 (6*n) ≤ 6*tally S 0 n + 12*tally (Changes S) 0 (6*n) :=
  six_prefix_with (fun _ e => e) h.six_copy n

theorem lower_twos {S : Nat → Prop} (h : Invariant S) (j : Nat) :
    ∃ C, ∀ n, 2^j*tally S 0 n ≤ tally S 0 (2^j*n)+C*tally (Changes S) 0 (2^j*n) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨C,H⟩ := ih
    refine ⟨2*C+1,?_⟩
    intro n
    have hd := (double_interval h 0 (2^j*n)).2
    rw [Nat.mul_zero] at hd
    have hi := Nat.mul_le_mul_left C (tally_mono (Changes S) 0
      (by omega : 2^j*n≤2*(2^j*n)))
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^j) n,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    have := H n
    omega

theorem upper_sixes_with {S V : Nat → Prop}
    (hv : ∀ n, Changes S n → V n) (h : ∀ n, ¬ V (2*n) → S (6*n+4) → S n) (j : Nat) :
    ∃ C, ∀ n, tally S 0 (6^j*n) ≤ 6^j*tally S 0 n+C*tally V 0 (6^j*n) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨C,H⟩ := ih
    refine ⟨6*C+12,?_⟩
    intro n
    have hd := six_prefix_with hv h (6^j*n)
    have hi := Nat.mul_le_mul_left C (tally_mono V 0
      (by omega : 6^j*n≤6*(6^j*n)))
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 6 (6^j),Nat.add_mul,Nat.mul_assoc]
    have := H n
    omega

theorem upper_sixes {S : Nat → Prop} (h : Invariant S) (j : Nat) :
    ∃ C, ∀ n, tally S 0 (6^j*n) ≤ 6^j*tally S 0 n+C*tally (Changes S) 0 (6^j*n) :=
  upper_sixes_with (fun _ e => e) h.six_copy j

end Collatz
