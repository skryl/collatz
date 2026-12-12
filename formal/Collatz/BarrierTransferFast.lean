import Collatz.BarrierPassNormal
import Collatz.Deadline

/-!
# The improved exponent with the original adaptive deadline
-/

namespace Collatz.Barrier

open Finset Collatz.Passage
open scoped Classical

private theorem small_rank {R L : ℕ} (h : R ≤ L) (X : ℕ)
    {r : ℝ} (hr : 96588952/100000000 < r) :
    (((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))).card:ℝ) ≤
      2^L * X * r^R := by
  have hl : (1/2:ℝ)^L ≤ r^R :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_filter_le _ _).trans
    (show (Icc 1 X).card ≤ X by simp))).trans
  calc
    (X:ℝ) = 2^L * X * (1/2:ℝ)^L := by
      rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem Fast.uniform_avoidance (h : Rate) (r : ℝ) (hr : 96588952/100000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R := by
  obtain ⟨C,hC,hb⟩ := Fast.bound_avg h r hr
  have hr' : 0 < r := by linarith
  let L : ℕ := 10000000
  have hL : (0:ℝ) < 2^L := by positivity
  refine ⟨2*C+2^L,by positivity,?_⟩
  intro R X
  by_cases hR : L ≤ R
  · by_cases hX : 2^R ≤ X
    · have hpos : 0 < X := (Nat.two_pow_pos R).trans_le hX
      have hx : X+1 ≤ 2^(X.log2+1) :=
        (Nat.log2_lt hpos.ne').mp (Nat.lt_succ_self X.log2)
      have he : Descent.Rejected R ∅ (128*(X.log2+1)) = Descent.Avoids R (128*(X.log2+1)) := by
        funext n
        simp only [Descent.rejected_iff, notMem_empty, and_false, exists_false, or_false]
      rw [← he,avg_card]
      apply (mul_le_mul_of_nonneg_left (hb R hR _ _ (hX.trans (Nat.le_succ X)) hx)
        (by positivity : 0 ≤ (X:ℝ)+1)).trans
      have hx' : (X+1:ℝ) ≤ 2*X := by exact_mod_cast (show X+1 ≤ 2*X by omega)
      calc
        _ ≤ (2*X:ℝ) * (C * r^R) := mul_le_mul_of_nonneg_right hx' (by positivity)
        _ = 2*C*X*r^R := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hL.le
    · have he : ((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        have hu := (mem_Icc.mp (mem_filter.mp hn).1).2
        have hz : 2^R < n := (mem_filter.mp hn).2 0 (Nat.zero_le _)
        omega
      rw [he, card_empty, Nat.cast_zero]
      positivity
  · apply (small_rank (le_of_not_ge hR) X hr).trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)

private theorem fast_subset {B X R : ℕ} (hb : 2^R ≤ B) :
    Deadline.stalled B X ⊆ (Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1))) := by
  intro n hn
  obtain ⟨hx,hs⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hx, fun i hi => ?_⟩
  by_contra! h
  obtain ⟨j,hj,he⟩ := Deadline.barrier_time (mem_Icc.mp hx).1 hi (h.trans hb)
  exact (hs j hj).not_ge he

theorem Fast.barrier_power (h : Rate) (a : ℝ) (ha : 0 < a)
    (hr : (96588952/100000000:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (Deadline.stalled B X).card * (B:ℝ)^a ≤ K * X := by
  let u := (2:ℝ)^a
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨C,hC,h⟩ := Fast.uniform_avoidance h (1/u) ((lt_div_iff₀ hu).mpr hr)
  refine ⟨C*u, by positivity, ?_⟩
  intro B hB X
  let R := B.log2
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (fast_subset (X := X) (Nat.log2_self_le hB.ne')))).trans (h R X)
  have h₂ : (B:ℝ)^a ≤ u^(R+1) := by
    have hb : (B:ℝ) ≤ 2^(R+1) := by
      exact_mod_cast ((Nat.log2_lt hB.ne').mp (Nat.lt_succ_self R)).le
    apply (Real.rpow_le_rpow (Nat.cast_nonneg B) hb ha.le).trans_eq
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [div_pow, one_pow, pow_succ]
  field_simp

theorem barrier_adaptive (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (Deadline.stalled B X).card * (B:ℝ)^(500699/10000000:ℝ) ≤ K * X :=
  Fast.barrier_power h _ (by norm_num) Fast.gain

end Collatz.Barrier
