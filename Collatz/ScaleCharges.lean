import Collatz.NarrowBand
import Collatz.ScaleStep

/-!
# Accounting for marked labels at their actual scales

Use the common denominator 2^M to count the fraction of a prefix
occupied by marked labels. Geometrically separated contractions
charge distinct powers of two. No supremum over scales is needed.
-/
namespace Collatz

noncomputable def chargeAt (F : Nat → Prop) (M j : Nat) :=
  2^(M-j) * tally F 0 (2*2^j)

noncomputable def chargeOn (F : Nat → Prop) (M l w : Nat) :=
  windowSum (chargeAt F M) l w

theorem chargePoint (F : Nat → Prop) {A B X M j r : Nat}
    (ha : 0<A) (hab : A≤B) (hx : X*A ≤ 2^j*B) (hz : 2^j*B≤8*(X*A))
    (hr : r≤2^j) (hj : j≤M) :
    2^M*tally (fun n => Nearby F r (A*n/B)) 0 X ≤ (16*r*X)*chargeAt F M j := by
  have hn := Nat.le_trans (nearby_count F r (2^j))
    (Nat.mul_le_mul_left _ (tally_mono F 0 (by omega : 2^j+r≤2*2^j)))
  have hc := Nat.le_trans (tally_contract (Nearby F r) ha hab hx)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [Nat.mul_assoc _ (tally _ _ _),← Nat.pow_sub_mul_pow 2 hj]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  unfold chargeAt
  calc
    _ = (2^j*B)*(2*r*(2^(M-j)*tally F 0 (2*2^j))) := by ac_rfl
    _ ≤ 8*(X*A)*(2*r*(2^(M-j)*tally F 0 (2*2^j))) := Nat.mul_le_mul_right _ hz
    _ = _ := by grind

theorem tally_charges {R : Nat → Prop} {B : Nat → Nat → Prop} {f loc : Nat → Nat}
    {W X C : Nat} (hi : ∀ i, R i → ∀ j, R j → loc i=loc j → i=j)
    (hc : ∀ i, R i → W*tally (B i) 0 X ≤ C*f (loc i)) (l w : Nat) :
    W*tally (fun n => ∃ i, R i ∧ l≤loc i ∧ loc i<l+w ∧ B i n) 0 X ≤ C*windowSum f l w := by
  induction w with
  | zero =>
    rw [tally_zero (fun _ _ h => by obtain ⟨_,_,_,_,_⟩ := h; omega),Nat.mul_zero]
    exact Nat.zero_le _
  | succ w ih =>
    rw [windowSum,Nat.mul_add]
    by_cases h : ∃ i, R i ∧ loc i=l+w
    · obtain ⟨i,hr,he⟩ := h
      have e := hc i hr
      rw [he] at e
      apply Nat.le_trans _ (Nat.add_le_add ih e)
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      apply tally_either
      rintro n ⟨j,hj,hl,hu,hb⟩
      by_cases hm : loc j=l+w
      · rw [hi _ hj _ hr (hm.trans he.symm)] at hb
        exact .inr hb
      · exact .inl ⟨j,hj,hl,by omega,hb⟩
    · apply Nat.le_trans _ (Nat.le_trans ih (Nat.le_add_right _ _))
      apply Nat.mul_le_mul_left
      apply tally_subset
      rintro n ⟨i,hr,hl,hu,hb⟩
      have : loc i≠l+w := fun e => h ⟨i,hr,e⟩
      exact ⟨i,hr,hl,by omega,hb⟩

theorem charge_distinct {R : Nat → Prop} {B : Nat → Nat → Prop} {f loc : Nat → Nat}
    {W X C l w : Nat} (hl : ∀ i, R i → l≤loc i ∧ loc i<l+w)
    (hi : ∀ i, R i → ∀ j, R j → loc i=loc j → i=j)
    (hc : ∀ i, R i → W*tally (B i) 0 X ≤ C*f (loc i)) :
    W*tally (fun n => ∃ i, R i ∧ B i n) 0 X ≤ C*windowSum f l w := by
  apply Nat.le_trans _ (tally_charges hi hc l w)
  apply Nat.mul_le_mul_left
  apply tally_subset
  rintro n ⟨i,hr,hb⟩
  exact ⟨i,hr,(hl i hr).1,(hl i hr).2,hb⟩

def rowPlace (h k d i : Nat) := h+1-(d+(3^(k-i)).log2)

theorem trit_log_mono {i j : Nat} (hi : i<j) : (3^i).log2 < (3^j).log2 := by
  apply (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide) : 0<3^j))).mpr
  rw [Nat.pow_succ']
  exact Nat.le_trans (Nat.mul_le_mul (by decide : 2≤3)
    (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))))
    (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hi)

theorem trit_log_upper (i : Nat) : (3^i).log2≤2*i := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    (Nat.pow_le_pow_left (by decide) _)

theorem rowPlace_bounds {l k h d i D : Nat} (hi : l≤i) (he : i≤k) (hd : d≤D) :
    h-(D+2*(k-l)) ≤ rowPlace h k d i ∧ rowPlace h k d i ≤ h+1 := by
  have := trit_log_upper (k-i)
  unfold rowPlace
  omega

theorem rowPlace_col_inj {h k d e : Nat}
    (hp : 0<rowPlace h k d k) (hg : rowPlace h k d k=rowPlace h k e k) : d=e := by
  unfold rowPlace at *
  omega

theorem rowPlace_row_inj {h k d i j : Nat}
    (hi : i≤k) (hj : j≤k) (hp : 0<rowPlace h k d i) (hg : rowPlace h k d i=rowPlace h k d j) :
    i=j := by
  unfold rowPlace at *
  rcases Nat.lt_trichotomy i j with ha|ha|ha
  · have := trit_log_mono (by omega : k-j<k-i); omega
  · exact ha
  · have := trit_log_mono (by omega : k-i<k-j); omega

end Collatz
