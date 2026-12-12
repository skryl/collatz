import Collatz.Passage
import Collatz.AdaptiveCover

/-!
# Initial passage bound on a half-open sample

Apply the finite descent count on the least dyadic interval covering
the sample. That interval has size at most twice the sample size, and
its deadline is no later than the requested one.
-/

namespace Collatz.Passage

open Finset
open scoped Classical

noncomputable def base (x R : ℕ) (A : Finset ℕ) : ℝ :=
  17920000 * (128*(x:ℝ)+1) * (R+33 : ℝ) * ((9659067/10000000 : ℝ)^R + A.card / (2:ℝ)^R)

private theorem sum_loss (R : ℕ) (A : Finset ℕ) (s N : ℕ) :
    ∑ n ∈ range N, loss R A s n =
      (((range N).filter fun n => 0 < n ∧ Descent.Rejected R A s n).card : ℝ) := by
  unfold loss
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Relate the positive inclusive sample to the half-open average. -/
theorem avg_card (R : ℕ) (A : Finset ℕ) (s X : ℕ) :
    (((Icc 1 X).filter (Descent.Rejected R A s)).card : ℝ) =
      (X+1 : ℝ) * avg (X+1) (loss R A s) := by
  have he : ((range (X+1)).filter fun n => 0 < n ∧ Descent.Rejected R A s n) =
      (Icc 1 X).filter (Descent.Rejected R A s) := by
    ext n
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h, hp, hr⟩
      exact ⟨⟨hp, Nat.lt_succ_iff.mp h⟩, hr⟩
    · rintro ⟨⟨hp, h⟩, hr⟩
      exact ⟨Nat.lt_succ_iff.mpr h, hp, hr⟩
  rw [avg, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), sum_loss, he]

/-- A later deadline can only reduce the loss. -/
theorem loss_mono (R : ℕ) (A : Finset ℕ) (s t N : ℕ) (h : s ≤ t) :
    avg N (loss R A t) ≤ avg N (loss R A s) := by
  rw [avg, avg, sum_loss, sum_loss]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, hp, ht⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn, hp, fun i hi => ht i (hi.trans h)⟩

private theorem dyadic_cover {x R N : ℕ} (hN : N ≤ 2^x) (hm : 2^R ≤ N) :
    ∃ y : ℕ, R ≤ y ∧ y ≤ x ∧ N ≤ 2^y ∧ 2^y ≤ 2*N := by
  have he : ∃ i : ℕ, N ≤ 2^i := ⟨x, hN⟩
  let y := Nat.find he
  have hy : N ≤ 2^y := Nat.find_spec he
  have hr : R ≤ y := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hm.trans hy)
  refine ⟨y, hr, Nat.find_min' he hN, hy, ?_⟩
  cases h : y with
  | zero =>
    have hn := (Nat.two_pow_pos R).trans_le hm
    rw [pow_zero]
    omega
  | succ i =>
    have hi : (2:ℕ)^i < N := lt_of_not_ge (Nat.find_min he (show i < y by omega))
    rw [pow_succ']
    omega

private theorem rejected_le_base {x R N y : ℕ} (A : Finset ℕ)
    (hR : 8 ≤ R) (hr : R ≤ y) (hx : y ≤ x) (hn : 2^y ≤ 2*N) :
    ((Descent.rejected y R A).card : ℝ) ≤ base x R A * N := by
  have hy : (2:ℝ)^y ≤ 2*N := by exact_mod_cast hn
  have hd : (2:ℝ)^(y-R) ≤ 2*N / 2^R := by
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [← pow_add, Nat.sub_add_cancel hr]
  apply (Adaptive.rejected_card y R hR A).trans
  calc
    _ ≤ 8960000 * (128*x+1 : ℝ) * (R+33 : ℝ) * (9659067/10000000 : ℝ)^R * (2*N) +
        8960000 * (128*x+1 : ℝ) * (R+33 : ℝ) * A.card * (2*N / (2:ℝ)^R) := by
      gcongr <;> norm_num
    _ = base x R A * N := by unfold base; ring

/-- The finite descent bound with a general sample size and enlarged deadline. -/
theorem avg_base (x R N : ℕ) (A : Finset ℕ) (hR : 8 ≤ R) (hN : N ≤ 2^x)
    (hm : 2^R ≤ N) : avg N (loss R A (128*x)) ≤ base x R A := by
  obtain ⟨y, hr, hx, hy, hn⟩ := dyadic_cover hN hm
  apply (loss_mono R A (128*y) (128*x) N (Nat.mul_le_mul_left _ hx)).trans
  have hp : (0:ℝ) < N := by exact_mod_cast (Nat.two_pow_pos R).trans_le hm
  rw [avg, sum_loss]
  apply (div_le_iff₀ hp).mpr
  apply le_trans _ (rejected_le_base A hR hr hx hn)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n h
  obtain ⟨hl, hpos, ht⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (mem_range.mp hl).le.trans hy⟩, ht⟩

end Collatz.Passage
