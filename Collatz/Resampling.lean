import Collatz.Stretch

/-!
# Counting errors near a contracted argument

A single small exceptional set is tested on a short list of
contractions and on a bounded interval of offsets at each one.
All estimates refer to prefix counts on the integer line.
-/
namespace Collatz

def Nearby (P : Nat → Prop) (r n : Nat) : Prop := ∃ i, i<r ∧ P (n+i)

theorem nearby_count (P : Nat → Prop) (r X : Nat) :
    tally (Nearby P r) 0 X ≤ r*tally P 0 (X+r) := by
  induction r with
  | zero =>
    rw [tally_zero (P := Nearby P 0) (fun _ _ h => by obtain ⟨_,h,_⟩ := h; omega)]
    omega
  | succ r ih =>
    have sub (n : Nat) (h : Nearby P (r+1) n) : Nearby P r n ∨ P (n+r) := by
      obtain ⟨i,hi,h⟩ := h
      by_cases e : i=r
      · subst i; exact .inr h
      · exact .inl ⟨i,by omega,h⟩
    have ht := tally_either sub 0 X
    rw [tally_shift,Nat.zero_add] at ht
    have hd := tally_add P 0 r X
    rw [Nat.add_comm r X,Nat.zero_add] at hd
    have hg := tally_mono P 0 (show X+r≤X+(r+1) by omega)
    have hh := Nat.mul_le_mul_left r hg
    rw [Nat.succ_mul r]
    omega

theorem CountBound.near {P : Nat → Prop} {W C L X r : Nat}
    (h : CountBound P W C L) (hr : r≤L) (hx : L≤X) :
    W*tally (Nearby P r) 0 X ≤ 2*r*C*X := by
  calc
    _ ≤ W*(r*tally P 0 (X+r)) := Nat.mul_le_mul_left _ (nearby_count _ _ _)
    _ = r*(W*tally P 0 (X+r)) := by ac_rfl
    _ ≤ r*(C*(X+r)) := Nat.mul_le_mul_left _ (h _ (by omega))
    _ ≤ r*(C*(2*X)) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left C (by omega))
    _ = _ := by ac_rfl

theorem CountBound.resample {P : Nat → Prop} {W C L X r A B : Nat}
    (h : CountBound P W C L) (hl : 0<L) (hr : r≤L) (ha : 0<A) (hb : A≤B)
    (hx : L*B≤X*A) :
    W*tally (fun n => Nearby P r (A*n/B)) 0 X ≤ 8*r*C*X := by
  let Z := X*A/B+1
  have hB : 0<B := by omega
  have h₁ : L≤Z := Nat.le_trans ((Nat.le_div_iff_mul_le hB).mpr hx) (Nat.le_succ _)
  have h₂ : X*A ≤ Z*B ∧ Z*B ≤ 2*(X*A) := by
    unfold Z
    have hq := Nat.mod_add_div (X*A) B
    have ht := Nat.mod_lt (X*A) hB
    have hw := Nat.le_trans (Nat.le_mul_of_pos_left B hl) hx
    rw [Nat.succ_mul (X*A/B),Nat.mul_comm (X*A/B)]
    omega
  have ht := tally_contract (Nearby P r) ha hb h₂.1
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = W*(tally (fun n => Nearby P r (A*n/B)) 0 X * A) := by ac_rfl
    _ ≤ W*(2*tally (Nearby P r) 0 Z * B) := Nat.mul_le_mul_left _ ht
    _ = 2*B*(W*tally (Nearby P r) 0 Z) := by ac_rfl
    _ ≤ 2*B*(2*r*C*Z) := Nat.mul_le_mul_left _ (h.near hr h₁)
    _ = 4*r*C*(Z*B) := by grind
    _ ≤ 4*r*C*(2*(X*A)) := Nat.mul_le_mul_left _ h₂.2
    _ = _ := by grind

/-- Union bound on any consecutive set of possible exponents. -/
theorem tally_band {P : Nat → Nat → Prop} {L U W C X : Nat}
    (h : ∀ j, L≤j → j≤L+U → W*tally (P j) 0 X ≤ C) :
    W*tally (fun n => ∃ j, L≤j ∧ j≤L+U ∧ P j n) 0 X ≤ (U+1)*C := by
  induction U with
  | zero =>
    rw [Nat.one_mul]
    apply Nat.le_trans _ (h L (by omega) (by omega))
    apply Nat.mul_le_mul_left
    apply tally_subset
    rintro n ⟨j,hl,hu,hj⟩
    rwa [show L=j by omega]
  | succ U ih =>
    have sub (n : Nat) (hn : ∃ j, L≤j ∧ j≤L+(U+1) ∧ P j n) :
        (∃ j, L≤j ∧ j≤L+U ∧ P j n) ∨ P (L+(U+1)) n := by
      obtain ⟨j,hl,hu,he⟩ := hn
      by_cases e : j=L+(U+1)
      · subst j; exact .inr he
      · exact .inl ⟨j,hl,by omega,he⟩
    have ht := Nat.mul_le_mul_left W (tally_either sub 0 X)
    rw [Nat.mul_add] at ht
    have h₁ := ih (fun j hj he => h _ hj (by omega))
    have h₂ := h (L+(U+1)) (by omega) (by omega)
    rw [Nat.succ_mul (U+1)]
    omega

end Collatz
