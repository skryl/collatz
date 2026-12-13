import Collatz.ScaleCharges

/-!
# Aligning the row and column costs

The contracted grid at row d and exponent i has label size within
a factor eight of 2^(rowPlace h k d i). Thus an entire row costs a
single sum of marked fractions across nearby binary scales.
-/
namespace Collatz

structure GridSize (t k X Y h : Nat) : Prop where
  low : 2^h≤Y
  high : Y≤2^(h+1)
  ratio : 3^k≤2^t
  scale : X=Y*2^t/3^k

theorem GridSize.pos {t k X Y h : Nat} (g : GridSize t k X Y h) : 0<Y ∧ 0<X := by
  have hy := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g.low
  refine ⟨hy,Nat.lt_of_lt_of_le hy ?_⟩
  rw [g.scale,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
  exact Nat.mul_le_mul_left _ g.ratio

theorem GridSize.expand {t k X Y h : Nat} (g : GridSize t k X Y h) :
    X*3^k≤2^(h+1)*2^t ∧ 2^h*2^t≤2*(X*3^k) := by
  have a : X*3^k≤Y*2^t ∧ Y*2^t<(X+1)*3^k := by
    rw [g.scale]; exact div_bounds (Nat.pow_pos (by decide))
  exact ⟨Nat.le_trans a.1 (Nat.mul_le_mul_right _ g.high),
    Nat.le_trans (Nat.mul_le_mul_right _ g.low) (Nat.le_trans (Nat.le_of_lt a.2)
      (by rw [← Nat.mul_assoc 2]; exact Nat.mul_le_mul_right _ (by have := g.pos;omega)))⟩

private theorem place_arith {A B r H j : Nat} (he : j+r=H+1)
    (hu : A*2^r≤2^(H+1)*B) (hl : 2^H*B ≤ 4*(A*2^r)) :
    A≤2^j*B ∧ 2^j*B≤8*A := by
  have hz : 2^j*B*2^r=2^(H+1)*B := by rw [Nat.mul_right_comm,← Nat.pow_add,he]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos r)
    rwa [hz]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos r)
    rw [hz,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    omega

theorem GridSize.place {t k X Y h d i : Nat} (g : GridSize t k X Y h)
    (hi : i≤k) (hp : 0<rowPlace h k d i) :
    X*3^i ≤ 2^(rowPlace h k d i)*2^(t+d) ∧
    2^(rowPlace h k d i)*2^(t+d)≤8*(X*3^i) := by
  let r := d+(3^(k-i)).log2
  have h₁ : 2^r≤2^d*3^(k-i) := by
    unfold r
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have h₂ : 2^d*3^(k-i)≤2*2^r := by
    unfold r
    rw [Nat.pow_add,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by rw [← Nat.pow_succ']; exact Nat.le_of_lt Nat.lt_log2_self)
  have he : X*3^i*(2^d*3^(k-i))=X*3^k*2^d := by
    rw [Nat.mul_comm (2^d),← Nat.mul_assoc,Nat.mul_assoc X (3^i),← Nat.pow_add,
      Nat.add_sub_of_le hi]
  obtain ⟨hu,hl⟩ := g.expand
  apply place_arith (r := r) (H := h) (by unfold rowPlace at hp ⊢;unfold r;omega)
  · apply Nat.le_trans (Nat.mul_le_mul_left _ h₁)
    rw [he,Nat.pow_add 2 t,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hu
  · rw [Nat.pow_add 2 t,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hl)
    rw [Nat.mul_assoc 2,← he]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h₂))
    rw [Nat.mul_left_comm (X*3^i)]
    omega

theorem GridSize.point {t k X Y h d i r M : Nat} (g : GridSize t k X Y h)
    (hi : i≤k) (hp : 20≤rowPlace h k d i) (hm : h+1≤M) (hr : r≤1000001)
    (F : Nat → Prop) :
    2^M*tally (fun n => Nearby F r (scaled (2^(t+d)) n i)) 0 X ≤
      (16*r*X)*chargeAt F M (rowPlace h k d i) := by
  obtain ⟨he,hf⟩ := g.place hi (by omega : 0<rowPlace h k d i)
  have h₁ := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) hi) g.ratio
  have h₂ : r≤2^(rowPlace h k d i) :=
    Nat.le_trans (by omega : r≤2^20) (Nat.pow_le_pow_right (by decide) hp)
  exact chargePoint F (Nat.pow_pos (by decide))
    (Nat.le_trans h₁ (Nat.pow_le_pow_right (by decide) (by omega))) he hf h₂
    (by unfold rowPlace;omega)

/-- All rows and the top column can be estimated using the same
prefix sums. The interval [s,s+w) must cover the relevant exponents. -/
structure ChargeGrid (t l k D X Y h M s w : Nat) : Prop extends GridSize t k X Y h where
  start : 20≤s
  rangeLow : s+D+2*(k-l)≤h
  rangeHigh : h+1<s+w
  cap : h+1≤M

theorem ChargeGrid.inside {t l k D X Y h M s w d i : Nat}
    (c : ChargeGrid t l k D X Y h M s w) (hd : d≤D) (hl : l≤i) (hi : i≤k) :
    s≤rowPlace h k d i ∧ rowPlace h k d i<s+w := by
  have := c.rangeLow
  have := c.rangeHigh
  have := rowPlace_bounds (h := h) hl hi hd
  omega

theorem ChargeGrid.row {t l k D X Y h M s w d : Nat}
    (c : ChargeGrid t l k D X Y h M s w) (hd : d≤D) (F : Nat → Prop) :
    2^M*tally (rowHit F t l k d) 0 X ≤ (16*1000001*X)*chargeOn F M s w := by
  have hloc (i : Nat) (hr : l≤i ∧ i≤k) := c.inside hd hr.1 hr.2
  have h₁ (i : Nat) (hr : l≤i ∧ i≤k) := Nat.le_trans c.start (hloc i hr).1
  have he := charge_distinct (B := fun i n => Nearby F 1000001 (scaled (2^(t+d)) n i))
    hloc (fun i hi j hj hh => rowPlace_row_inj hi.2 hj.2 (by have := h₁ i hi;omega) hh)
    (fun i hi => c.toGridSize.point hi.2 (h₁ i hi) c.cap (Nat.le_refl _) F)
  apply Nat.le_trans _ he
  exact Nat.mul_le_mul_left _ (tally_subset (fun _ e => by
    obtain ⟨j,hj,hk,h⟩ := e;exact ⟨j,⟨hj,hk⟩,h⟩) _ _)

theorem ChargeGrid.column {t l k D X Y h M s w : Nat}
    (c : ChargeGrid t l k D X Y h M s w) (hl : l≤k) (F : Nat → Prop) :
    2^M*tally (columnHit F t k D) 0 X ≤ (16*12*X)*chargeOn F M s w := by
  have hloc (d : Nat) (hr : d≤D) := c.inside hr hl (Nat.le_refl _)
  have h₁ (d : Nat) (hr : d≤D) := Nat.le_trans c.start (hloc d hr).1
  have he := charge_distinct (B := fun d n => Nearby F 12 (scaled (2^(t+d)) n k))
    hloc (fun i hi _ _ hh => rowPlace_col_inj (by have := h₁ i hi;omega) hh)
    (fun d hd => c.toGridSize.point (Nat.le_refl _) (h₁ d hd) c.cap (by decide : 12≤1000001) F)
  apply Nat.le_trans _ he
  exact Nat.mul_le_mul_left _ (tally_subset (fun _ e => by
    obtain ⟨j,_,hk,h⟩ := e;exact ⟨j,hk,h⟩) _ _)

end Collatz
