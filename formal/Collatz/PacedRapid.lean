import Collatz.PacedCount
import Collatz.PacedDeadline

/-!
# A family of clocks from the variable slope estimate

The parameters specify a local budget, an outer clock C and
a maximum virtual rank R+R/V. The price for the optional local
acceleration appears explicitly in both rate comparisons.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset
open scoped Classical

/-- A certificate for one choice of virtual rank and outer clock. -/
structure Cadence (z : ℝ) where
  c : Budget
  V : ℕ
  C : ℕ
  lo : 33 ≤ C
  hi : C ≤ 128
  room : c.B+9 ≤ C
  nesting : c.N ≤ 2*V
  initial : 1/2 < z
  upper : c.price z ≤ 9659067/10000000
  lower : (9659067/10000000:ℝ)^(V+1) ≤ (c.price z)^V
  tangent : ∃ j, let A := (V+1)*c.N
                 let E := 2*V-c.N
                 (C-10)*E*10^j ≤ 10*A*9^j ∧
                 9*A*9^j ≤ (C-10)*E*10^j ∧
                 ((j+1)*A+c.B*(V*c.N))*9^j ≤ C*A*9^j + (C-10)*E*10^j

namespace Cadence

variable {z : ℝ} (s : Cadence z)

private def enough (R q : ℕ) : Prop :=
  (s.c.price z)^R ≤ (9659067/10000000:ℝ)^q

noncomputable def pivotRank (R : ℕ) : ℕ :=
  Nat.findGreatest (s.enough R) (R + R/s.V)

include s in
private theorem pos : 0 < z := lt_trans (by norm_num) s.initial

private theorem cheap : z ≤ s.c.price z := by
  unfold Budget.price
  exact le_mul_of_one_le_right s.pos.le
    (Real.one_le_rpow (by norm_num) (by positivity))

private theorem young (R : ℕ) : s.enough R R :=
  pow_le_pow_left₀ (s.pos.le.trans s.cheap) s.upper _

theorem pivot_bounds (R : ℕ) :
    R ≤ s.pivotRank R ∧ s.pivotRank R ≤ R+R/s.V :=
  ⟨Nat.le_findGreatest (Nat.le_add_right _ _) (s.young R),
    Nat.findGreatest_le (P := s.enough R) _⟩

private theorem comparison (R : ℕ) :
    (9659067/10000000:ℝ)^(s.pivotRank R+1) ≤ (s.c.price z)^R := by
  by_cases h : s.pivotRank R < R + R/s.V
  · have hh := Nat.findGreatest_is_greatest (P := s.enough R)
      (show s.pivotRank R < s.pivotRank R + 1 by omega) h
    exact le_of_not_ge hh
  let a : ℝ := 9659067/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hv : 0 < s.V := by have := s.c.lift.1; have := s.nesting; omega
  have hpos := s.pos.trans_le s.cheap
  have ht : (s.V+1)*R ≤ (s.pivotRank R + 1)*s.V := by
    have he := Nat.lt_mul_div_succ R hv
    have hp := Nat.mul_le_mul_left s.V (le_of_not_gt h)
    linarith only [he,hp]
  apply le_of_pow_le_pow_left₀ hv.ne' (by positivity)
  rw [← pow_mul, pow_right_comm (s.c.price z)]
  exact (pow_le_pow_of_le_one ha.le (by unfold a; norm_num) ht).trans (by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) s.lower _)

/-- Only the ranks, budget and bases of the outer scheme are used.
The local estimate comes directly from `motion` via `defects_bound`. -/
noncomputable def tuned : Scheme where
  liftRank := s.c.floorRank
  stage := s.pivotRank
  budget R := s.c.B*R
  duration q := q+q/14
  drop q := q/10
  localBase := s.c.price z
  base := s.c.price z
  base_ge := s.initial.trans_le s.cheap
  local_pos := s.pos.trans_le s.cheap
  local_le := le_trans s.upper (by norm_num)
  scales := by
    intro R
    obtain ⟨hl,hu⟩ := s.pivot_bounds R
    have hN := s.c.lift.1
    have hb := Nat.mul_le_mul_right R
      (show s.c.B ≤ 128 by have := s.room; have := s.hi; omega)
    have he : R/s.V ≤ 2*R/s.c.N := by
      rw [← Nat.mul_div_mul_left R s.V (by decide : 0 < 2)]
      exact Nat.div_le_div_left s.nesting (by omega)
    have hs : 2*R/s.c.N ≤ 2*R/30 := Nat.div_le_div_left hN (by decide)
    unfold Budget.floorRank
    omega
  duration_mono := by intro x y h; dsimp; omega
  drop_mono := by intro x y h; dsimp; omega
  room := by intro q h; omega
  rounds := by
    intro R hR Q hQ
    unfold Budget.floorRank at hQ
    have ht : 2*R/s.c.N ≤ 2*R/30 := Nat.div_le_div_left s.c.lift.1 (by decide)
    have hh := Nat.mul_le_mul_right R s.c.room
    exact ⟨1, by omega, by omega⟩

theorem setup : Setup s.tuned s.C := by
  have hN : 0 < s.c.N := by have := s.c.lift.1; omega
  have hv := s.nesting
  have hV : 0 < s.V := by omega
  constructor
  · obtain ⟨j,hl,hr,hp⟩ := s.tangent
    refine fund s.tuned s.C (s.V*s.c.N) ((s.V+1)*s.c.N) (s.c.B*(s.V*s.c.N))
      (2*s.V-s.c.N) j s.lo s.hi (by positivity) ?_ ?_ ?_ ?_ hl hr hp
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ s.room
    · intro R
      dsimp [tuned]
      exact le_of_eq (by ring)
    · intro R
      have hh := Nat.mul_le_mul_left s.V (s.pivot_bounds R).2
      have hi := Nat.mul_div_le R s.V
      have he : s.V*s.pivotRank R ≤ (s.V+1)*R := by linarith only [hh,hi]
      dsimp [tuned]
      linarith only [Nat.mul_le_mul_left s.c.N he]
    intro R
    dsimp [tuned, Budget.floorRank]
    have ht := Nat.lt_mul_div_succ (2*R) hN
    have hi : (s.c.N+2)*R ≤ s.c.N*(R+2*R/s.c.N+1) := by linarith only [ht]
    have he : (s.V+1)*s.c.N+(2*s.V-s.c.N) = s.V*(s.c.N+2) := by
      linarith only [Nat.sub_add_cancel hv]
    rw [he]
    linarith only [Nat.mul_le_mul_left s.V hi]
  · intro R
    exact Nat.findGreatest_spec (P := s.enough R)
      (Nat.le_add_right _ _) (s.young R)
  intro R
  have h := s.comparison R
  rw [pow_succ] at h
  change (9659067/10000000:ℝ)^s.pivotRank R ≤ 2 * (s.c.price z)^R
  linarith only [h, show 0 ≤ (9659067/10000000:ℝ)^s.pivotRank R by positivity]

theorem local_estimate (h : Flexible s.c.mode z) : Local s.tuned := by
  apply defects_bound s.c (by have := s.room; have := s.hi; omega) s.pos _ h
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ s.pos.le (s.cheap.trans s.upper) _) (by norm_num)).trans (by norm_num)

theorem avoidance (h : Flexible s.c.mode z) (r : ℝ) (hr : s.c.price z < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (s.C*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  uniform_avoidance s.tuned s.C s.setup (s.local_estimate h) r hr

theorem ordinary (h : Flexible s.c.mode z) (a : ℝ) (ha : 0 < a)
    (hr : z * (2:ℝ)^(a+1/(s.c.w:ℝ)) < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled s.C B X).card * (B:ℝ)^a ≤ K * X := by
  apply barrier_power s.tuned s.C s.setup (s.local_estimate h) a ha
  rw [Real.rpow_add (by norm_num)] at hr
  change z * (2:ℝ)^(1/(s.c.w:ℝ)) * (2:ℝ)^a < 1
  rwa [mul_assoc, mul_comm ((2:ℝ)^(1/(s.c.w:ℝ)))]

end Cadence
end Collatz.Barrier.Plan.Paced
