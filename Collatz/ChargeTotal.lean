import Collatz.AdaptiveStep

/-!
# Total cost of marking changes of the copied color

All sums use a common denominator 2^M. When we add over the
binary scales, the variation on the previous level costs at most
half the current total. This avoids taking a supremum over prefixes.
-/
namespace Collatz

theorem windowSum_le {f g : Nat → Nat} {l w : Nat}
    (h : ∀ i, l≤i → i<l+w → f i≤g i) :
    windowSum f l w ≤ windowSum g l w := by
  induction w with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [windowSum,windowSum]
    exact Nat.add_le_add (ih (fun i hi he => h i hi (by omega))) (h _ (by omega) (by omega))

theorem windowSum_cover (f : Nat → Nat) {l w z : Nat} (h : l+w≤z) :
    windowSum f l w≤windowSum f 0 z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [windowSum_add _ 0 (l+w),windowSum_add _ 0 l,Nat.zero_add]
  omega

theorem windowSum_scale {f g : Nat → Nat} {l w c : Nat}
    (h : ∀ i, l≤i → i<l+w → f i=c*g i) :
    windowSum f l w = c*windowSum g l w := by
  induction w with
  | zero => simp [windowSum]
  | succ w ih =>
    rw [windowSum,windowSum,ih (fun i hi he => h i hi (by omega)),
      h _ (by omega) (by omega),Nat.mul_add]

theorem chargeOn_scale (F : Nat → Prop) {M b l w : Nat} (h : b+(l+w)≤M) :
    chargeOn F M l w=2^b * chargeOn F (M-b) l w := by
  apply windowSum_scale
  intro i hi he
  unfold chargeAt
  rw [show M-i=b+(M-b-i) by omega,Nat.pow_add,Nat.mul_assoc]

theorem chargeOn_union {P Q R : Nat → Prop}
    (h : ∀ n, P n → Q n ∨ R n) (M l w : Nat) :
    chargeOn P M l w ≤ chargeOn Q M l w + chargeOn R M l w := by
  unfold chargeOn
  induction w with
  | zero => simp [windowSum]
  | succ w ih =>
    have e := Nat.mul_le_mul_left (2^(M-(l+w))) (tally_either h 0 (2*2^(l+w)))
    rw [Nat.mul_add] at e
    rw [windowSum,windowSum.eq_2 _ l w,windowSum.eq_2 _ l w]
    unfold chargeAt
    unfold chargeAt at ih
    omega

theorem chargeAt_double (E : Nat → Prop) {M j : Nat} (hj : j<M) :
    chargeAt (fun i => E (2*i)) M j ≤ 2*chargeAt E M (j+1) := by
  unfold chargeAt
  rw [Nat.pow_succ' (n := j),← Nat.mul_assoc 2,← Nat.pow_succ' (n := M-(j+1)),
    show (M-(j+1)).succ=M-j by omega]
  exact Nat.mul_le_mul_left _ (tally_even_le _ _)

theorem chargeOn_double (E : Nat → Prop) {M w : Nat} (hw : w≤M) :
    chargeOn (fun i => E (2*i)) M 0 w ≤ 2*chargeOn E M 1 w := by
  unfold chargeOn
  induction w with
  | zero => simp [windowSum]
  | succ w ih =>
    rw [windowSum,windowSum.eq_2 _ 1 w,Nat.mul_add,Nat.zero_add,Nat.add_comm 1 w]
    exact Nat.add_le_add (ih (by omega)) (chargeAt_double _ (by omega))

theorem chargeAt_variation {P E : Nat → Prop} (h : CopiesExcept P E) {M j : Nat}
    (hj : j+2≤M) :
    2*chargeAt (Changes P) M (j+1) ≤ chargeAt (Changes P) M j+12*chargeAt E M (j+2) := by
  have he := h.variation (2*2^j)
  have hz := tally_mono E 0 (show 2*(2*2^j)+2 ≤ 2*2^(j+2) by
    rw [Nat.pow_add];have := Nat.two_pow_pos j;omega)
  have hv : tally (Changes P) 0 (2*2^(j+1)) ≤
      tally (Changes P) 0 (2*2^j)+3*tally E 0 (2*2^(j+2)) := by
    rw [Nat.pow_succ' (n := j)]
    omega
  have g := Nat.mul_le_mul_left (2^(M-j)) hv
  rw [Nat.mul_add] at g
  unfold chargeAt
  rw [← Nat.mul_assoc 2,← Nat.pow_succ' (n := M-(j+1)),show (M-(j+1)).succ=M-j by omega]
  apply Nat.le_trans g
  apply Nat.add_le_add_left
  rw [show M-j=2+(M-(j+2)) by omega,Nat.pow_add]
  exact Nat.le_of_eq (by grind)

theorem chargeOn_variation {P E : Nat → Prop} (h : CopiesExcept P E) {M w : Nat}
    (hw : w+1≤M) :
    2*chargeOn (Changes P) M 0 w ≤
      4*2^M+chargeOn (Changes P) M 0 w+12*chargeOn E M 1 w := by
  have aux (d : Nat) (hd : d+1≤M) :
      2*chargeOn (Changes P) M 0 d ≤
        4*2^M+chargeOn (Changes P) M 0 (d-1)+12*chargeOn E M 1 d := by
    induction d with
    | zero => simp [chargeOn,windowSum]
    | succ d ih =>
      cases d with
      | zero =>
        have hv := Nat.mul_le_mul_left (2^M) (tally_le (Changes P) 0 2)
        simp only [chargeOn,windowSum,chargeAt,Nat.zero_add,Nat.sub_zero,Nat.pow_zero,
          Nat.mul_one,Nat.sub_self]
        omega
      | succ d =>
        have ht := ih (by omega)
        have e := chargeAt_variation (M := M) (j := d) h (by omega)
        unfold chargeOn at ht ⊢
        rw [show d+1+1-1=d+1 by omega,windowSum,windowSum.eq_2 (chargeAt (Changes P) M) 0 d,
          windowSum.eq_2 _ 1 (d+1),Nat.zero_add,Nat.zero_add,show 1+(d+1)=d+2 by omega]
        rw [show d+1-1=d by omega,windowSum.eq_2 (chargeAt (Changes P) M) 0 d,Nat.zero_add] at ht
        omega
  have := aux w hw
  have h₁ : chargeOn (Changes P) M 0 (w-1) ≤ chargeOn (Changes P) M 0 w :=
    windowSum_cover _ (by omega)
  omega

theorem CopiesExcept.total {P E : Nat → Prop} (h : CopiesExcept P E) {M w : Nat}
    (hw : w+1≤M) :
    chargeOn (Fault P E) M 0 w ≤ 4*2^M+14*chargeOn E M 0 (w+1) := by
  have hu := chargeOn_union (P := Fault P E) (Q := Changes P) (R := fun i => E (2*i))
    (fun _ e => e) M 0 w
  have := chargeOn_variation h hw
  have := chargeOn_double E (by omega : w≤M)
  have h₁ : chargeOn E M 1 w ≤ chargeOn E M 0 (w+1) := windowSum_cover _ (by omega)
  omega

end Collatz
