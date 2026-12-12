import Collatz.BarrierPlanFinite

/-!
# Timing the adaptive descent by geometric contraction

Track the gap from the virtual rank after each adaptive step. The number
of steps spent so far and the contraction of the gap together bound the
whole clock, including the budget reserved below the lifted rank.
-/

namespace Collatz.Barrier.Plan.Paced

/-- The inequality needed at adaptive step index `i`, with virtual rank
`S`, terminal budget `B` and minimum remaining gap `Z`. -/
def pays (C i S B Z : ℕ) : Prop :=
  ((i+1)*S+B)*9^i ≤ C*S*9^i + (C-10)*Z*10^i

/-- A single index suffices. At the minimum of the slack, the increment
of the exponential crosses the slope of the linear term. -/
theorem tangent {C A D E h : ℕ}
    (left : (C-10)*E*10^h ≤ 10*A*9^h)
    (right : 9*A*9^h ≤ (C-10)*E*10^h)
    (pivot : pays C h A D E) (i : ℕ) : pays C i A D E := by
  have up : ∀ j ≥ h, 9*A*9^j ≤ (C-10)*E*10^j := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul right (Nat.pow_le_pow_left (by decide) _)
  have down : ∀ j < h, (C-10)*E*10^j ≤ 9*A*9^j := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ h from hj)
    rw [pow_add 10 (j+1) k, pow_add 9 (j+1) k, ← mul_assoc, ← mul_assoc] at left
    have hh := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 9 ≤ 10) k)).trans left
    have hv := Nat.le_of_mul_le_mul_right hh (by positivity)
    rw [pow_succ, pow_succ] at hv
    linarith only [hv]
  rcases le_total h i with hi | hi
  · induction i,hi using Nat.le_induction with
    | base => exact pivot
    | succ i hi ih =>
      unfold pays at ih ⊢
      rw [pow_succ, pow_succ]
      linarith only [ih, up i hi]
  · induction hi using Nat.decreasingInduction with
    | self => exact pivot
    | of_succ i hi ih =>
      unfold pays at ih ⊢
      rw [pow_succ, pow_succ] at ih
      linarith only [ih, down i hi]

private theorem pays.transfer {C i S B Z a D E : ℕ}
    (hc : 10 ≤ C) (hi : 9 ≤ i) (hb : B ≤ D) (hz : E+a ≤ Z)
    (hp : pays C i (S+a) D E) : pays C i S B Z := by
  have ha := Nat.mul_le_mul_left ((C-10)*a) (Nat.pow_le_pow_left (by decide : 9 ≤ 10) i)
  have hh := Nat.mul_le_mul_right (a*9^i) (show 10 ≤ i+1 by omega)
  have he := congrArg (fun k => k*a*9^i) (Nat.sub_add_cancel hc)
  have hs := Nat.mul_le_mul_right (9^i) hb
  have ht := Nat.mul_le_mul_left ((C-10)*10^i) hz
  unfold pays at hp ⊢

  linarith only [hp, ha, hh, he, hs, ht]

/-- An adaptive descent certificate. The first two bounds retain the
existing transfer constants in the exceptional-set estimates. -/
structure Funding (P : Scheme) (C : ℕ) : Prop where
  lo : 33 ≤ C
  hi : C ≤ 128
  start : ∀ R, P.budget R ≤ C * R
  all : ∀ R i, pays C i (P.stage R) (P.budget R) (P.liftRank R + 1 - P.stage R)

/-- Ranks and costs may be bounded by rationals with a common
denominator `W`. The gap allowance `E` is measured at the largest
permitted virtual rank, so no lower bound beyond `R` is needed. -/
theorem fund (P : Scheme) (C W A D E h : ℕ)
    (lo : 33 ≤ C) (hi : C ≤ 128) (hw : 0 < W) (hd : D + 9*W ≤ C*W)
    (cost : ∀ R, W*P.budget R ≤ D*R)
    (stage : ∀ R, W*P.stage R ≤ A*R)
    (lift : ∀ R, (A+E)*R ≤ W*(P.liftRank R + 1))
    (left : (C-10)*E*10^h ≤ 10*A*9^h)
    (right : 9*A*9^h ≤ (C-10)*E*10^h)
    (pivot : ((h+1)*A+D)*9^h ≤ C*A*9^h + (C-10)*E*10^h) : Funding P C := by
  have budget : ∀ R, P.budget R + 9*R ≤ C*R := by
    intro R
    apply Nat.le_of_mul_le_mul_left _ hw
    linarith only [cost R, Nat.mul_le_mul_right R hd]
  refine ⟨lo, hi, fun R => by have := budget R; omega, ?_⟩
  intro R i
  obtain ⟨hs,hl,_⟩ := P.scales R
  by_cases hsmall : i < 9
  · unfold pays
    apply le_add_right
    apply Nat.mul_le_mul_right
    have ht := Nat.mul_le_mul_left (C-9) hs
    have he := congrArg (fun k => k*P.stage R) (Nat.sub_add_cancel (show 9 ≤ C by omega))
    have he' := congrArg (fun k => k*R) (Nat.sub_add_cancel (show 9 ≤ C by omega))

    linarith only [ht, he, he', budget R, Nat.mul_le_mul_right (P.stage R) (show i+1 ≤ 9 by omega)]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (stage R)
  have hz : E*R+a ≤ W*(P.liftRank R+1-P.stage R) := by
    have he := Nat.sub_add_cancel (show P.stage R ≤ P.liftRank R+1 by omega)
    linarith only [ha, lift R, congrArg (W * ·) he]
  have hx : pays C i (W*P.stage R+a) (D*R) (E*R) := by
    rw [← ha]
    have ht := tangent (C := C) left right pivot i
    unfold pays at ht ⊢
    linarith only [Nat.mul_le_mul_right R ht]
  have hx' := hx.transfer (by omega) (by omega) (cost R) hz
  unfold pays at hx' ⊢
  apply Nat.le_of_mul_le_mul_left _ hw
  linarith only [hx']

/-- The time and gap inequalities after `i` adaptive steps. -/
def Ready (S r q t : ℕ) : Prop := ∃ i : ℕ,
    t+10*(q-S) ≤ i*S+10*(r-S) ∧ 10^i*(q-S) ≤ 9^i*(r-S)

theorem initial (S r : ℕ) : Ready S r r 0 := ⟨0, by simp⟩

theorem advance {S r q t j : ℕ} (hq : S < q)
    (ht : Ready S r q t) (hj : j ≤ q) :
    Ready S r (Adaptive.nextRank S q) (t+j) := by
  have hg : 10*(Adaptive.nextRank S q-S) ≤ 9*(q-S) := by
    unfold Adaptive.nextRank
    split <;> omega
  obtain ⟨i,ht,hi⟩ := ht
  refine ⟨i+1, ?_, ?_⟩
  · rw [Nat.succ_mul i]
    omega
  rw [pow_succ, pow_succ, mul_assoc, mul_assoc]
  exact (Nat.mul_le_mul_left (10^i) hg).trans (by
    rw [mul_left_comm, mul_left_comm (9^i)]
    exact Nat.mul_le_mul_left 9 hi)

theorem Funding.reserve {P : Scheme} {C R r q t : ℕ} (hc : Funding P C)
    (hq : P.liftRank R < q) (hr : q ≤ r) (ht : Ready (P.stage R) r q t) :
    t+q+P.budget R ≤ C*r := by
  obtain ⟨i,ht,hi⟩ := ht
  have hv := (P.scales R).2.1
  have hs := (hc.all R i)
  unfold pays at hs
  have hg := (Nat.mul_le_mul_left (10^i)
    (Nat.sub_le_sub_right hq (P.stage R))).trans hi
  have hd : (i+1)*P.stage R + P.budget R ≤ C*P.stage R + (C-10)*(r-P.stage R) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 9^i by positivity)
    linarith only [hs, Nat.mul_le_mul_left (C-10) hg]
  rw [Nat.succ_mul i] at hd
  have h₁ := congrArg (fun k => k*(r-P.stage R))
    (Nat.sub_add_cancel (show 10 ≤ C by have := hc.lo; omega))
  have h₂ := congrArg (C * ·) (Nat.sub_add_cancel (show P.stage R ≤ r by omega))
  have h₃ : t + q ≤ i*P.stage R + P.stage R + 10*(r-P.stage R) := by omega
  linarith only [h₁,h₂,h₃,hd]

end Collatz.Barrier.Plan.Paced
