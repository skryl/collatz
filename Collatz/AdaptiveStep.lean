import Collatz.ChargeGrid

/-!
# A step with a local sum of error fractions

The low digit count and the number of good times have exponentially
small tails. For each remaining input that fails to transfer, either
a column test fails or every row with small translation has a mark.
-/
namespace Collatz

def Defeated (F : Nat → Prop) (t l k u n : Nat) : Prop :=
  64*u≤goodTimes t (256*u) n ∧
    ∀ d, d<256*u → shiftGood t d n → rowHit F t l k d n

def TransferError (P : Nat → Prop) (t k n : Nat) : Prop :=
  ∃ m, scaled (2^t) n k ≤ m ∧ m ≤ scaled (2^t) n k+2 ∧ P m ∧ ¬ P n

theorem CopiedColor.transfer_error {S P E : Nat → Prop} (c : CopiedColor S P E)
    {t k n : Nat} (l u : Nat) (he : TransferError P t k n) :
    Changes S n ∨ OffBand t l k u n ∨ columnHit (Fault P E) t k (256*u) n ∨
      Defeated (Fault P E) t l k u n := by
  obtain ⟨m,hl,hm,hp,hn⟩ := he
  by_cases hs : Changes S n
  · exact .inl hs
  have hs' : S n ↔ S (n+1) := Classical.byContradiction hs
  right
  by_cases hb : OffBand t l k u n
  · exact .inl hb
  unfold OffBand at hb
  right
  by_cases hc : columnHit (Fault P E) t k (256*u) n
  · exact .inl hc
  right
  refine ⟨by omega,fun d hd hg => ?_⟩
  apply Classical.byContradiction
  intro hr
  have ht := c.copies.column hc hl hm hp d (by omega)
  have := digitCount_later t d n
  have h := c.row hr hg (by omega) (by omega) ht
  exact hn (c.pair _ h (hs'.mp h))

theorem tally_four {P A B C D : Nat → Prop} (h : ∀ n, P n → A n ∨ B n ∨ C n ∨ D n) (X : Nat) :
    tally P 0 X ≤ tally A 0 X + tally B 0 X + tally C 0 X + tally D 0 X := by
  have h₁ := tally_either h 0 X
  have h₂ := tally_either (P := fun n => B n ∨ C n ∨ D n) (Q := B)
    (R := fun n => C n ∨ D n) (fun _ e => e) 0 X
  have h₃ := tally_either (P := fun n => C n ∨ D n) (Q := C) (R := D)
    (fun _ e => e) 0 X
  omega

theorem ChargeGrid.defeated {t l k u X Y h M s w : Nat}
    (c : ChargeGrid t l k (256*u) X Y h M s w) (hu : 0<u) (F : Nat → Prop) :
    2^M*tally (Defeated F t l k u) 0 X ≤ 4*((16*1000001*X)*chargeOn F M s w) :=
  many_rows (B := rowHit F t l k) hu (fun _ e => e.1)
    (fun _ hd => c.row (Nat.le_of_lt hd) F) (fun _ e => e.2)

theorem ChargeGrid.error {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {t l k u X Y h M s w D : Nat} (c : ChargeGrid t l k (256*u) X Y h M s w)
    (hu : 0<u) (hm : u≤M) (hl : l≤k)
    (hs : 2^u*tally (Changes S) 0 X ≤ D*X)
    (hb : 2^u*tally (OffBand t l k u) 0 X ≤ 6*X) :
    2^M*tally (TransferError P t k) 0 X ≤
      (2^(M-u)*(D+6)+64000256*chargeOn (Fault P E) M s w)*X := by
  have he := Nat.mul_le_mul_left (2^M)
    (tally_four (fun n => hc.transfer_error (t := t) (k := k) (n := n) l u) X)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at he
  apply Nat.le_trans he
  have ha : 2^M*tally (Changes S) 0 X + 2^M*tally (OffBand t l k u) 0 X ≤
      2^(M-u)*(D+6)*X := by
    rw [← Nat.pow_sub_mul_pow 2 hm,Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_add,
      Nat.mul_assoc,Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hs hb)
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha (c.column hl (Fault P E)))
    (c.defeated hu (Fault P E)))
  exact Nat.le_of_eq (by grind)

theorem ChargeGrid.compare {P : Nat → Prop} {t l k D X Y h M s w N A : Nat}
    (c : ChargeGrid t l k D X Y h M s w) (hn : 0<N)
    (he : 2^M*tally (TransferError P t k) 0 X ≤ A*X) : LossStep P N (2^M) A Y X := by
  have hi : loss P N X*Y ≤ loss P N Y*X + tally (TransferError P t k) 0 X*(N*Y) := by
    apply loss_compare hn
    intro i hix hn' hp
    obtain ⟨hl,hu⟩ := align_grid (Nat.pow_pos (by decide)) c.ratio c.toGridSize.pos.1 c.scale hix
    exact Classical.byContradiction fun e => hn' ⟨_,hl,hu,hp,e⟩
  unfold LossStep
  apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
  rw [Nat.mul_add,← Nat.mul_assoc (2^M) (tally _ _ _)]
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.mul_le_mul_right _ he) (Nat.le_of_eq (by ac_rfl))

theorem adaptive_step {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {v a m X Y h M s w N D : Nat}
    (c : ChargeGrid (2*m) (m-margin a v) (m+margin a v) (256*(a*a)) X Y h M s w)
    (hn : 0<N) (ha : 0<a) (hb : 32≤v) (hv : 2^(a*a)≤v) (hm : m≤16*(v*v)) (hh : 40*(v*v)≤h)
    (hs : ∀ x, 0<x → CountBound (Changes S) x D (2^(x*x))) :
    LossStep P N (2^M) (2^(M-a*a)*(D+6) + 64000256*chargeOn (Fault P E) M s w) Y X := by
  have hu := Nat.mul_pos ha ha
  have h₀ := Nat.le_trans (Nat.le_mul_of_pos_right a ha)
    (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := a*a))) hv)
  have h₁ : a*a≤v := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hv
  have h₂ : v≤v*v := Nat.le_mul_of_pos_right v (by omega)
  have h₃ : 256*(a*a)≤h := Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) c.rangeLow)
  have h₄ := c.cap
  have hX : 2^h≤X := Nat.le_trans c.low (by
    rw [c.scale,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    exact Nat.mul_le_mul_left _ c.ratio)
  apply c.compare hn
  apply ChargeGrid.error hc c hu (by omega) (by omega)
  · apply hs _ (Nat.two_pow_pos _)
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := Nat.mul_le_mul hv hv;omega)) hX
  · apply offBand_bound ha h₀ hm
    have := Nat.mul_le_mul_right v hb
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hX

end Collatz
