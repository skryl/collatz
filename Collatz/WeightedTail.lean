import Collatz.WeightedIteration

/-!
# Cauchy tails with a common integer denominator

The masses in any finite run are expressed in units of 2^(-M).
Small tails of the marked fractions imply small tails of the step
costs because the other two terms telescope against 1/b.
-/
namespace Collatz

def SmallTail (c : Nat → Nat → Nat) : Prop :=
  ∀ B : Nat, ∃ L, ∀ b, L≤b → ∀ d M, ceilingAt (b+d)≤M →
    B*windowSum (c M) b d ≤ 2^M

def WeightedFinite (E : Nat → Prop) := SmallTail (scaleMass E)

private theorem telescope_aux {b d t s a : Nat} (hb : 0<b)
    (hi : b*(b+d)*s ≤ 4*d*t) (he : (b+d)*(b+d+1)*a ≤ 4*t) :
    b*(b+(d+1))*(s+a) ≤ 4*(d+1)*t := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b+d)
  have h := Nat.add_le_add (Nat.mul_le_mul_left (b+d+1) hi) (Nat.mul_le_mul_left b he)
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h (Nat.le_of_eq (by grind)))

theorem scaleNoise_sum {b d M : Nat} (hb : 128≤b) (hm : ceilingAt (b+d)≤M) :
    b*(b+d)*windowSum (scaleNoise M) b d ≤ 4*d*2^M := by
  induction d with
  | zero => simp [windowSum]
  | succ d ih =>
    have e := Nat.le_trans (ceiling_mono (by omega : b+d≤b+(d+1))) hm
    rw [windowSum]
    exact telescope_aux (by omega) (ih e) (noise_bound (by omega) e)

theorem scaleNoise_small : SmallTail scaleNoise := by
  refine fun B => ⟨128+4*B,fun b hb d M hm => ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<4*(b+d))
  rw [← Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.le_trans (scaleNoise_sum (by omega : 128≤b) hm)
    (Nat.mul_le_mul_right _ (by omega : 4*d≤4*(b+d))))
  apply Nat.mul_le_mul_right
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem windowSum_pair_add (f g : Nat → Nat) (b d : Nat) :
    windowSum (fun i => f i+g i) b d = windowSum f b d + windowSum g b d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [windowSum,windowSum,windowSum,ih];omega

theorem WeightedFinite.cost {E : Nat → Prop} (h : WeightedFinite E) : SmallTail (scaleCost E) := by
  intro B
  obtain ⟨L,hL⟩ := h (2*B)
  obtain ⟨R,hR⟩ := scaleNoise_small (2*B)
  refine ⟨L+R,fun b hb d M hm => ?_⟩
  have g := hL b (by omega) d M hm
  have e := hR b (by omega) d M hm
  unfold scaleCost
  rw [windowSum_pair_add,Nat.mul_add]
  rw [Nat.mul_assoc] at g e
  omega

theorem WeightedFinite.subset {P Q : Nat → Prop} (h : WeightedFinite Q)
    (g : ∀ n, P n → Q n) : WeightedFinite P := by
  intro B
  obtain ⟨L,hL⟩ := h B
  refine ⟨L,fun b hb d M hm => Nat.le_trans ?_ (hL b hb d M hm)⟩
  apply Nat.mul_le_mul_left
  apply windowSum_le
  intro i _ _
  apply Nat.mul_le_mul_left
  apply windowSum_le
  intro j _ _
  exact Nat.mul_le_mul_left _ (tally_subset g _ _)

theorem weighted_empty {P : Nat → Prop} (h : ∀ n, ¬ P n) : WeightedFinite P := by
  have hz (M b : Nat) : scaleMass P M b=0 := by
    have he (k : Nat) : chargeOn P (M-b) 0 k=0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold chargeOn at ih ⊢
        rw [windowSum,ih,chargeAt,tally_zero (fun _ _ => h _),Nat.mul_zero]
    rw [scaleMass,he,Nat.mul_zero]
  have ht (M b d : Nat) : windowSum (scaleMass P M) b d = 0 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [windowSum,ih,hz]
  exact fun B => ⟨0,fun b _ d M _ => by rw [ht,Nat.mul_zero];exact Nat.zero_le _⟩

end Collatz
