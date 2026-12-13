import Collatz.ChargeTotal
import Collatz.GridLanding
import Collatz.Iteration

/-!
# Selecting a low-cost window within a prescribed range of scales

Let K=v². Split part of [rK,rK+K/4] into disjoint windows of
width 4096av. At least one of them has cost at most 32768a/v times
the total cost. This works separately at each of the 24 locations
needed to pass from K to 4K.
-/
namespace Collatz

theorem window_average (f : Nat → Nat) {L J w z : Nat} (hj : 0<J) (hl : L+J*w≤z) :
    ∃ s, L≤s ∧ s+w≤L+J*w ∧ J*windowSum f s w≤windowSum f 0 z := by
  apply Classical.byContradiction
  intro hn
  have aux (j : Nat) (h : j≤J) :
      j*(windowSum f 0 z+1) ≤ J*windowSum f L (j*w) := by
    induction j with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ j ih =>
      have hh := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hh
      have he : windowSum f 0 z+1 ≤ J*windowSum f (L+j*w) w :=
        Nat.lt_of_not_ge (fun g => hn ⟨_,by omega,by omega,g⟩)
      rw [Nat.succ_mul,Nat.succ_mul j,windowSum_add,Nat.mul_add J]
      exact Nat.add_le_add (ih (by omega)) he
  have ha := Nat.le_of_mul_le_mul_left (aux J (Nat.le_refl _)) hj
  have := windowSum_cover f hl
  omega

def widthAt (a v : Nat) := 4096*(a*v)
def windowCount (a v : Nat) := v/(16384*a)

theorem window_sizes {a v : Nat} (ha : 0<a) (hv : 65536*a≤v) :
    0<windowCount a v ∧ v≤32768*a*windowCount a v ∧
    4*(windowCount a v*widthAt a v)≤v*v ∧ 4*margin a v≤v*v := by
  have hs : 0<16384*a := by omega
  have hl : 0<windowCount a v := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hh : v<16384*a*(windowCount a v+1) := by
    have := Nat.mod_add_div v (16384*a)
    have := Nat.mod_lt v hs
    unfold windowCount
    rw [Nat.mul_succ];omega
  have hq := Nat.mul_div_le v (16384*a)
  change 16384*a*windowCount a v ≤ v at hq
  rw [Nat.mul_succ,Nat.mul_assoc] at hh
  refine ⟨hl,by rw [Nat.mul_assoc];omega,?_,?_⟩
  · unfold widthAt
    apply Nat.le_trans _ (Nat.mul_le_mul_right v hq)
    exact Nat.le_of_eq (by grind)
  · unfold margin
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

structure LightWindow (F : Nat → Prop) (M a v r h : Nat) : Prop where
  low : r*(v*v)≤h
  high : 4*h≤4*(r*(v*v))+v*v
  witness : ∃ s, 20≤s ∧ s+widthAt a v=h+2 ∧
    v*chargeOn F M s (widthAt a v) ≤
      32768*a*chargeOn F M 0 (162*(v*v))

theorem light_choice (F : Nat → Prop) (M : Nat) {a v r : Nat} (ha : 0<a) (hv : 65536*a≤v)
    (hr : 40≤r) (hr' : r≤160) : ∃ h, LightWindow F M a v r h := by
  obtain ⟨hj,h₁,h₂,_⟩ := window_sizes ha hv
  have hp : 0<v := by omega
  have hq := Nat.mul_pos hp hp
  have hl := Nat.mul_le_mul_right (v*v) hr
  have hu := Nat.mul_le_mul_right (v*v) hr'
  have hw : 2≤widthAt a v := by unfold widthAt;have := Nat.mul_pos ha hp;omega
  obtain ⟨s,hs,he,hm⟩ := window_average (chargeAt F M) (L := r*(v*v)) (w := widthAt a v)
    (z := 162*(v*v)) hj (by omega)
  refine ⟨s+widthAt a v-2,by omega,by omega,s,by omega,by omega,?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ h₁) (by
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hm)

theorem LightWindow.grid {F : Nat → Prop} {M a v r h Y z : Nat}
    (hw : LightWindow F M a v r h) (ha : 0<a) (hv : 65536*a≤v)
    (hr' : r≤155) (hm : 162*(v*v)≤M)
    (hl : 2^h≤Y) (hu : Y≤2^(h+1))
    (hz : (r+5)*(v*v)≤z) (hz' : z≤(r+6)*(v*v)) :
    ∃ m X s, m≤16*(v*v) ∧ 2^z≤X ∧ X≤2^(z+1) ∧
      ChargeGrid (2*m) (m-margin a v) (m+margin a v) (256*(a*a)) X Y h M s (widthAt a v) ∧
      v*chargeOn F M s (widthAt a v)≤32768*a*chargeOn F M 0 (162*(v*v)) := by
  obtain ⟨s,hs,he,hs'⟩ := hw.witness
  have h₁ := hw.low
  have h₂ := hw.high
  have h₃ := Nat.mul_le_mul_right (v*v) hr'
  have hp : 2≤v := by omega
  have h₄ := Nat.mul_le_mul hp hp
  rw [Nat.add_mul] at hz hz'
  have hj := (window_sizes ha hv).2.2.2
  obtain ⟨m,X,_,hb,grid,hx,hX⟩ := grid_landing (z := z) (by omega) hj hl hu (by omega) (by omega)
  refine ⟨m,X,s,hb,hx,hX,⟨grid,hs,?_,by omega,by omega⟩,hs'⟩
  have := Nat.mul_le_mul_left a (by omega : a≤v)
  have := Nat.mul_pos ha (by omega : 0<v)
  unfold widthAt at he
  unfold margin
  omega

end Collatz
