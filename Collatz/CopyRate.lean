import Collatz.Copying

/-!
# From exceptional even starts to all changes of a copied color

An upper bound of W times the exceptional count by C times the
interval length passes to the changes, with a loss for the bottom
L indices. This estimate will be used at several nearby resolutions.
-/
namespace Collatz

/-- The scaled count bound used throughout the argument. -/
def CountBound (P : Nat → Prop) (W C L : Nat) : Prop :=
  ∀ X, L≤X → W*tally P 0 X ≤ C*X

theorem CountBound.mono {P Q : Nat → Prop} {W C L : Nat} (h : CountBound Q W C L)
    (i : ∀ x, P x → Q x) : CountBound P W C L :=
  fun X hx => Nat.le_trans (Nat.mul_le_mul_left _ (tally_subset i 0 X)) (h _ hx)

theorem CountBound.union {P Q : Nat → Prop} {W C D L : Nat}
    (h : CountBound P W C L) (g : CountBound Q W D L) :
    CountBound (fun x => P x ∨ Q x) W (C+D) L := by
  intro X hx
  apply Nat.le_trans (Nat.mul_le_mul_left _ (tally_either (fun _ e => e) _ _))
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (h X hx) (g X hx)

/-- Any fixed power improvement over the reciprocal square root
of the binary logarithm. The rate is (log₂ X)^(-1/2 - 2/p). -/
def LogSaving (p : Nat) (P : Nat → Prop) : Prop :=
  ∃ C N : Nat, ∀ u : Nat, N≤u → CountBound P (u^(p+4)) C (2^(u^(2*p)))

theorem tally_even_le (E : Nat → Prop) (n : Nat) :
    tally (fun i => E (2*i)) 0 n ≤ tally E 0 (2*n) := by
  rw [tally_split]
  simp

theorem CopiesExcept.variation {P E : Nat → Prop} (h : CopiesExcept P E) (n : Nat) :
    tally (Changes P) 0 (2*n) ≤ tally (Changes P) 0 n + 3*tally E 0 (2*n+2) := by
  have first (i : Nat) (hi : Changes P (2*i+0)) : E (2*i) := by
    apply Classical.byContradiction
    intro he
    exact hi ((h i he).1.trans (h i he).2.symm)
  have second (i : Nat) (hi : Changes P (2*i+1)) :
      Changes P i ∨ E (2*i) ∨ E (2*(i+1)) := by
    apply Classical.byContradiction
    intro he
    have hl := (h i (fun e => he (.inr (.inl e)))).2
    have hr := (h (i+1) (fun e => he (.inr (.inr e)))).1
    rw [Nat.mul_succ] at hr
    exact he (.inl (fun hm => hi (hl.trans (hm.trans hr.symm))))
  have h₀ := tally_subset first 0 n
  have h₁ := tally_either second 0 n
  have h₂ := tally_either (Q := fun i => E (2*i)) (R := fun i => E (2*(i+1)))
    (P := fun i => E (2*i) ∨ E (2*(i+1))) (fun _ e => e) 0 n
  have ha := tally_even_le E n
  have hb := tally_even_le E (n+1)
  rw [Nat.mul_succ,Nat.add_comm n 1,tally_add _ 0 1 n,Nat.zero_add] at hb
  rw [tally_shift (fun i => E (2*i)) 0 n 1,Nat.zero_add] at h₂
  have hc := tally_mono E 0 (show 2*n≤2*n+2 by omega)
  rw [tally_split]
  omega

private theorem cost_halves {n m C : Nat} (hn : 4≤n) (hm : 2*m≤n+1) :
    18*C*m+3*(C*(2*m+2)) ≤ 18*C*n := by
  have h := Nat.mul_le_mul_left C hm
  have g := Nat.mul_le_mul_left C hn
  grind

theorem variation_bound {V E : Nat → Prop} {W C L : Nat}
    (h : ∀ n, tally V 0 (2*n) ≤ tally V 0 n + 3*tally E 0 (2*n+2))
    (he : CountBound E W C L) (hl : 4≤L) (n : Nat) :
    W*tally V 0 n ≤ W*L+18*C*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<L
    · exact Nat.le_trans (Nat.mul_le_mul_left W (Nat.le_trans (tally_le _ _ _) (Nat.le_of_lt hn)))
        (Nat.le_add_right _ _)
    let m := (n+1)/2
    have hm : n≤2*m ∧ 2*m≤n+1 := by unfold m; omega
    have hi := ih m (by omega)
    have hg := he (2*m+2) (by omega)
    have hw := cost_halves (C := C) (by omega : 4≤n) hm.2
    have hq := Nat.mul_le_mul_left W
      (Nat.le_trans (tally_mono V 0 hm.1) (h m))
    rw [Nat.mul_add,Nat.mul_left_comm W 3] at hq
    omega

theorem CopiesExcept.bound_aux {P E : Nat → Prop} {W C L : Nat}
    (h : CopiesExcept P E) (he : CountBound E W C L) (hl : 4≤L) (n : Nat) :
    W*tally (Changes P) 0 n ≤ W*L+18*C*n :=
  variation_bound h.variation he hl n

def Fault (P E : Nat → Prop) (n : Nat) : Prop := Changes P n ∨ E (2*n)

/-- An even exception at twice the current index and a nearby change
can be charged to the same exceptional set. -/
theorem CopiesExcept.fault_bound {P E : Nat → Prop} {W C L : Nat}
    (h : CopiesExcept P E) (he : CountBound E W C L) (hl : 4≤L) (hw : W≤L) :
    CountBound (Fault P E) W (1+20*C) (L*L) := by
  have h₁ : CountBound (Changes P) W (1+18*C) (L*L) := by
    intro X hx
    have := Nat.le_trans (Nat.mul_le_mul_right L hw) hx
    have := h.bound_aux he hl X
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have h₂ : CountBound (fun x => E (2*x)) W (2*C) (L*L) := by
    intro X hx
    apply Nat.le_trans (Nat.mul_le_mul_left W (tally_even_le _ _))
    rw [Nat.mul_comm 2 C,Nat.mul_assoc]
    exact he _ (Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<L)) hx)
      (by omega))
  rw [show 1+20*C=1+18*C+2*C by omega]
  exact h₁.union h₂

end Collatz
