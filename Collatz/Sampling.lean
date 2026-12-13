import Collatz.AutomaticSets
import Collatz.Distribution

/-!
# Restricting the free index to a set with frequent intervals

Each shift from zero through the maximum gap can be added to a finite
affine family. The window for the original index can be placed where
the gap bound holds. One of the shifts then supplies an allowed index.
-/

namespace Collatz

def FamilyHit (L x m : Nat) (a b : Nat → Nat) (k t z : Nat) : Prop :=
  steps t (x+m*k) = z ∧ ∀ i, i < L → steps t (b i+a i*k) = z

/-- A single clock and endpoint for every shift of the parameter by
0,...,D. The window in this lemma is measured in the free index k. -/
theorem shifted_supply (L x m D : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) (hc : ∀ i, i < L → Compatible (a i) m) :
    Supply 0 1 (fun k t z => ∀ j, j ≤ D → FamilyHit L x m a b (k+j) t z) := by
  let p := L+1
  have hp : 0<p := by unfold p; omega
  let slope := fun i => if i=L then m else a i
  let intercept := fun i => if i=L then x else b i
  let A := fun u => slope (u%p)
  let B := fun u => intercept (u%p) + A u*(u/p)
  have hA (u : Nat) (_ : u < p*(D+1)) : 0 < A u := by
    have := Nat.mod_lt u hp
    unfold A slope
    split
    · exact hm
    · exact ha _ (by unfold p at *; omega)
  have hC (u : Nat) (_ : u < p*(D+1)) : Compatible (A u) m := by
    have := Nat.mod_lt u hp
    unfold A slope
    split
    · exact Compatible.refl _
    · exact hc _ (by unfold p at *; omega)
  apply Supply.map (i := 0) (located_family (p*(D+1)) x m A B hm hA hC) hm (by decide)
  intro k t z H j hj
  rw [Nat.zero_add]
  have hit (i : Nat) (hi : i < p) : steps t (intercept i + slope i*(k+j)) = z := by
    have hu : i+p*j < p*(D+1) := by
      rw [Nat.mul_succ]
      have := Nat.mul_le_mul_left p hj
      omega
    have he := H.2 _ hu
    simp only [B,A,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add] at he
    rwa [Nat.add_comm k j, Nat.mul_add, ← Nat.add_assoc]
  constructor
  · simpa [intercept,slope] using hit L (by unfold p; omega)
  · intro i hi
    simpa [intercept,slope,Nat.ne_of_lt hi] using hit i (by unfold p; omega)

/-- From the ability to serve all bounded shifts, obtain an index in A
at every sufficiently distant scale. -/
theorem FrequentIntervals.restrict {A : Nat → Prop} (h : FrequentIntervals A)
    {P : Nat → Nat → Nat → Prop}
    (hs : ∀ D, Supply 0 1 (fun k t z => ∀ j, j ≤ D → P (k+j) t z)) :
    ∃ W, 0 < W ∧ Route (Band A W) P := by
  obtain ⟨D,U,hU,H⟩ := h
  let d := U+1
  have hd : 0<d := by unfold d; omega
  obtain ⟨K,C,hK,hC,R⟩ := hs D d hd
  refine ⟨d+D,by omega,K,C*d,hK,Nat.mul_pos hC hd,?_⟩
  intro z X hz hx
  have hX : 0 < X := Nat.lt_of_lt_of_le (Nat.mul_pos hK (by omega : 0 < z)) hx
  obtain ⟨u,hlo,hhi,hu⟩ := H X hX
  obtain ⟨k,t,⟨hl,hr⟩,ht,hp⟩ := R z u hz (Nat.le_trans hx hlo)
  simp only [Nat.one_mul,Nat.zero_add] at hl hr ht
  have hgap : k < u+X := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Nat.mul_add]
    rw [Nat.succ_mul d] at hr
    have : u < d*X := by unfold d; rw [Nat.succ_mul]; omega
    omega
  obtain ⟨j,hj,hj',ha⟩ := hu (k-u) (by omega)
  have hle : k ≤ d*X := by unfold d; rw [Nat.succ_mul]; omega
  refine ⟨j,t,⟨by omega,?_,ha⟩,?_,?_⟩
  · rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right D hX
    omega
  · rw [Nat.mul_assoc]
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ hle)
  · simpa only [Nat.add_sub_of_le (show k ≤ j by omega)] using hp (j-k) (by omega)

theorem FrequentIntervals.family {A : Nat → Prop} (h : FrequentIntervals A)
    (L x m : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) (hc : ∀ i, i < L → Compatible (a i) m) :
    ∃ W, 0 < W ∧ Route (Band A W) (FamilyHit L x m a b) :=
  h.restrict (fun D => shifted_supply L x m D a b hm ha hc)

theorem FrequentIntervals.block {A : Nat → Prop} (h : FrequentIntervals A)
    (L m r : Nat) (hm : 0 < m) :
    ∃ W, 0 < W ∧ Route (Band A W) (BlockHit L m r) := by
  obtain ⟨W,hW,H⟩ := h.family L r m (fun _ => m) (fun i => r+(i+1)) hm
    (fun _ _ => hm) (fun _ _ => Compatible.refl _)
  refine ⟨W,hW,H.mono (fun _ _ h => h) ?_⟩
  intro k t z hh i hi
  cases i with
  | zero => exact hh.1
  | succ i =>
    rw [Nat.add_right_comm r]
    exact hh.2 _ (by omega)

end Collatz
