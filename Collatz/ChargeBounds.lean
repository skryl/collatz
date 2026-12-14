import Collatz.WeightedCriterion

/-!
# Comparing scale charges

A bounded initial error in the normalized charges costs at most
a constant multiple of the summable noise term. This also embeds
a finite harmonic subseries in the weighted test.
-/
namespace Collatz

theorem chargeOn_dyadic (P : Nat → Prop) {w M : Nat} (hw : w≤M) :
    chargeOn P M 0 w = 2*2^(M-w)*dyadicCost P 0 1 w := by
  induction w with
  | zero => simp [dyadicCost,chargeOn,windowSum]
  | succ w ih =>
    specialize ih (by omega)
    unfold chargeOn at *
    rw [windowSum,ih,Nat.zero_add,chargeAt,dyadicCost,Nat.mul_zero,Nat.mul_one,
      show M-w=M-(w+1)+1 by omega,Nat.pow_succ' (n := M-(w+1)),
      Nat.pow_succ' (n := w),Nat.mul_add]
    grind

theorem WeightedFinite.compare {P Q : Nat → Prop} (h : WeightedFinite Q) (A C : Nat)
    (hc : ∀ M w : Nat, w≤M → chargeOn P M 0 w ≤ A*2^M + C*chargeOn Q M 0 w) :
    WeightedFinite P := by
  have step (M b : Nat) (hb : ceilingAt b≤M) :
      scaleMass P M b ≤ A*scaleNoise M b+C*scaleMass Q M b := by
    unfold ceilingAt at hb
    have g := Nat.mul_le_mul_left (tilt b) (hc (M-b) (extent b) (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm _ A,Nat.mul_left_comm _ C] at g
    unfold scaleMass scaleNoise
    exact Nat.le_trans g (Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.le_add_left _ _)) _)
  intro D
  obtain ⟨L,hL⟩ := scaleNoise_small (2*(D*A))
  obtain ⟨R,hR⟩ := h (2*(D*C))
  refine ⟨L+R,fun b hb w M hm => ?_⟩
  have ht : windowSum (scaleMass P M) b w ≤
      A*windowSum (scaleNoise M) b w+C*windowSum (scaleMass Q M) b w := by
    have g := windowSum_le (l := b) (w := w) (f := scaleMass P M)
      (g := fun i => A*scaleNoise M i+C*scaleMass Q M i)
      (fun i _ hi => step M i (Nat.le_trans (ceiling_mono (by omega)) hm))
    rw [windowSum_pair_add,windowSum_scale (f := fun i => A*scaleNoise M i) (c := A) (g := scaleNoise M) (by intros; rfl),
      windowSum_scale (f := fun i => C*scaleMass Q M i) (c := C) (g := scaleMass Q M) (by intros; rfl)] at g
    exact g
  have h₁ := hL b (by omega) w M hm
  have h₂ := hR b (by omega) w M hm
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₁ h₂
  apply Nat.le_trans (Nat.mul_le_mul_left D ht)
  rw [Nat.mul_add]
  omega

theorem HarmonicFinite.weighted {P : Nat → Prop} (h : HarmonicFinite P) :
    WeightedFinite P := by
  obtain ⟨C,hC⟩ := h
  apply (weighted_empty (P := fun _ => False) (fun _ e => e)).compare (2*C) 0
  intro M w hw
  rw [chargeOn_dyadic P hw,Nat.zero_mul,Nat.add_zero]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (hC w))
  rw [← Nat.pow_sub_mul_pow 2 hw]
  exact Nat.le_of_eq (by ac_rfl)

theorem WeightedFinite.either {P Q R : Nat → Prop} (h : WeightedFinite P)
    (g : WeightedFinite Q) (he : ∀ n, R n → P n ∨ Q n) : WeightedFinite R := by
  intro D
  obtain ⟨L,hL⟩ := h (2*D)
  obtain ⟨S,hS⟩ := g (2*D)
  refine ⟨L+S,fun b hb w M hm => ?_⟩
  have hs : windowSum (scaleMass R M) b w ≤
      windowSum (scaleMass P M) b w + windowSum (scaleMass Q M) b w := by
    rw [← windowSum_pair_add]
    apply windowSum_le
    intro i _ _
    unfold scaleMass
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (chargeOn_union he _ _ _)
  have h₁ := hL b (by omega) w M hm
  have h₂ := hS b (by omega) w M hm
  rw [Nat.mul_assoc] at h₁ h₂
  apply Nat.le_trans (Nat.mul_le_mul_left D hs)
  rw [Nat.mul_add]
  omega

end Collatz
