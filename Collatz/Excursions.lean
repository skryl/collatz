import Collatz.ChargeBounds
import Collatz.ThreeClocks

/-!
# The contribution of a new pair of color changes

At the two even endpoints 2n and 2n+2 the colors are those of
n and n+1. A difference there yields exactly one change across
the two child intervals. Equal endpoints yield either zero or
two changes. Thus only excursions of the form A B A create
additional variation.
-/
namespace Collatz

def Excursion (S : Nat → Prop) (n : Nat) :=
  n%2=0 ∧ Changes S n ∧ (S n ↔ S (n+2))

private theorem excursion_two {S : Nat → Prop} (h : Invariant S) (n : Nat) :
    tally (Changes S) (2*n) 2 = tally (Changes S) n 1 + 2*tally (Excursion S) (2*n) 2 := by
  rw [tally_add _ _ 1 1,tally_add (Excursion S) _ 1 1,tally_one,tally_one,tally_one,
    tally_one,tally_one]
  have hl := h.double n
  have hr := h.double (n+1)
  rw [Nat.mul_succ] at hr
  have he : 2*n%2=0 := by omega
  by_cases hn : S n <;> by_cases hm : S (2*n+1) <;> by_cases hp : S (n+1) <;>
    simp [Changes,Excursion,hl,hr,he,hn,hm,hp]

theorem excursion_count {S : Nat → Prop} (h : Invariant S) (X : Nat) :
    tally (Changes S) 0 (2*X) = tally (Changes S) 0 X + 2*tally (Excursion S) 0 (2*X) := by
  induction X with
  | zero => simp [tally]
  | succ X ih =>
    rw [Nat.mul_succ,tally_add,tally_add (Changes S) 0 X 1,tally_add (Excursion S),
      Nat.zero_add,Nat.zero_add,excursion_two h,ih]
    omega

theorem excursion_cost {S : Nat → Prop} (h : Invariant S) (k : Nat) :
    dyadicCost (Changes S) 0 1 k + tally (Changes S) 0 (2^k) =
      2^k*tally (Changes S) 0 1 + 4*dyadicCost (Excursion S) 0 1 k := by
  induction k with
  | zero => simp [dyadicCost]
  | succ k ih =>
    rw [dyadicCost,dyadicCost,Nat.mul_zero,Nat.mul_one,Nat.pow_succ',
      excursion_count h,Nat.mul_assoc 2 (2^k)]
    omega

theorem excursion_weight {S : Nat → Prop} (h : Invariant S) (hf : WeightedFinite (Excursion S)) :
    WeightedFinite (Changes S) := by
  apply hf.compare 2 4
  intro M w hw
  have he := excursion_cost h w
  have ht := Nat.mul_le_mul_left (2^w) (tally_le (Changes S) 0 1)
  rw [Nat.mul_one] at ht
  have g := Nat.mul_le_mul_left (2*2^(M-w)) (show dyadicCost (Changes S) 0 1 w ≤
    2^w + 4*dyadicCost (Excursion S) 0 1 w by omega)
  rw [Nat.mul_add,Nat.mul_assoc 2 (2^(M-w)) (2^w),Nat.pow_sub_mul_pow _ hw,Nat.mul_left_comm _ 4] at g
  rw [chargeOn_dyadic _ hw,chargeOn_dyadic _ hw]
  exact g

/-- A component excursion whose exterior labels have already
merged at the bit deadline. The whole window of length w+1 has
only two distinct labels at that time. -/
def FastExcursion (w n : Nat) :=
  0<n ∧ n%2=0 ∧ ¬ Linked n (n+1) ∧
  steps (bitDeadline n) n = steps (bitDeadline n) (n+2) ∧
  ∀ e, e≤w → steps (bitDeadline n) (n+e) = steps (bitDeadline n) n ∨
    steps (bitDeadline n) (n+e) = steps (bitDeadline n) (n+1)

theorem excursion_or_wide {S : Nat → Prop} (h : Invariant S) {n w : Nat}
    (hn : 0<n) (he : Excursion S n) (hw : 2≤w) : FastExcursion w n ∨ Wide w n := by
  have hl : ¬ Linked n (n+1) := fun g => he.2.1 (g.iff_of_invariant h)
  have ht : steps (bitDeadline n) n ≠ steps (bitDeadline n) (n+1) :=
    fun e => hl (same_component_of_agreement hn (by omega) e)
  by_cases hv : Wide w n
  · exact .inr hv
  have hu := two_labels hv (by omega : 1≤w) ht
  refine .inl ⟨hn,he.1,hl,?_,hu⟩
  rcases hu 2 hw with e|e
  · exact e.symm
  · have g := same_component_of_agreement (by omega : 0<n+2) (by omega : 0<n+1) e
    exact False.elim (he.2.1 (he.2.2.trans (g.iff_of_invariant h)))

theorem fast_excursion_diverges (hd : DenseComponents) {S : Nat → Prop} (hs : Invariant S)
    {x y : Nat} (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬S y) {w : Nat} (hw : 2≤w) :
    ¬WeightedFinite (FastExcursion w) := by
  intro h
  apply proper_cut_weighted hd hs hx hy h₁ h₂
  apply excursion_weight hs
  have hz : HarmonicFinite (fun n => n=0) := harmonic_at_zero fun _ hn => Nat.ne_of_gt hn
  apply h.either ((wide_harmonic w).either hz (R := fun n => Wide w n ∨ n=0) (fun _ e => e) |>.weighted)
  intro n he
  by_cases hn : 0<n
  · exact (excursion_or_wide hs hn he hw).imp_right Or.inl
  · exact .inr (.inr (by omega))

theorem fast_excursion_criterion (hd : DenseComponents) {w : Nat} (hw : 2≤w) :
    Conjecture ↔ WeightedFinite (FastExcursion w) := by
  constructor
  · intro h
    apply weighted_empty
    rintro n ⟨hn,_,he,_⟩
    exact he (((linked_one_iff hn).mpr (h _ hn)).trans
      ((linked_one_iff (by omega : 0<n+1)).mpr (h _ (by omega))).symm)
  · intro h x hx
    exact Classical.byContradiction fun hn => fast_excursion_diverges hd home_invariant
      (by decide : 0<1) hx (.inr .refl) (fun e => hn (e.resolve_left (Nat.ne_of_gt hx))) hw h

end Collatz
