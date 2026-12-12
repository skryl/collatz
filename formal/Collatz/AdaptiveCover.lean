import Collatz.AdaptiveParity
import Collatz.DescentLanding

/-!
# Counting the exceptional starts and first landings

At each stage, use the first crossing of the next threshold. The
relative reconstruction error is controlled by the reached rank.
The rank weights are summable independently of the initial rank.
-/

namespace Collatz.Adaptive

open Finset Collatz.Descent
open scoped Classical

noncomputable def atStage (r R q : ℕ) : Finset ℕ :=
  (range (128*r+1)).biUnion fun t => (blocked R q).biUnion (fiber r q t)

noncomputable def exceptions (r R : ℕ) : Finset ℕ :=
  (Ioc R r).biUnion (atStage r R)

private theorem stage_card {r R q : ℕ} (hR : 8 ≤ R) (hq : R < q) (hr : q ≤ r) :
    ((atStage r R q).card : ℝ) ≤
      (128*r+1 : ℝ) * 64 * 2^r * (9659067/10000000:ℝ)^R *
        ((q+1 : ℝ) * (9993/10000:ℝ)^(q-R)) := by
  have hi : (atStage r R q).card ≤ (range (128*r+1)).card *
      ((blocked R q).card * (16 * (q+1) * 2^(r-q))) :=
    card_biUnion_le_card_mul _ _ _ fun t _ =>
      card_biUnion_le_card_mul _ _ _ fun v _ => fiber_card (hR.trans hq.le) hr t v
  rw [card_range] at hi
  apply (Nat.cast_le (α := ℝ) |>.mpr hi).trans
  push_cast
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (blocked_card hq) (by positivity)) (by positivity)).trans
  have hp : (2:ℝ)^q * 2^(r-q) = 2^r := by rw [← pow_add, Nat.add_sub_of_le hr]
  rw [← hp]
  exact le_of_eq (by ring)

private theorem sum_bound (R r : ℕ) :
    (∑ q ∈ Ioc R r, (q+1 : ℝ)*(9993/10000 : ℝ)^(q-R)) ≤
      70000 * (R+33 : ℝ) := by
  let z : ℝ := 9993/10000
  have hz : 0 < z := by unfold z; norm_num
  have aux : ∀ k b : ℕ, R ≤ b → r < b + k →
      (∑ q ∈ Icc b r, (q+1 : ℝ)*z^(q-R)) ≤ 1500 * (b+1500 : ℝ) * z^(b-R) := by
    intro k
    induction k with
    | zero =>
      intro b _ h
      rw [Icc_eq_empty_of_lt (by omega : r < b), sum_empty]
      positivity
    | succ k ih =>
      intro b hb h
      by_cases hr : b ≤ r
      · have he : Icc b r = insert b (Icc (b+1) r) := by
          ext q
          simp only [mem_Icc, mem_insert]
          omega
        rw [he, sum_insert (by simp)]
        apply (add_le_add_right (ih (b+1) (by omega) (by omega)) _).trans
        rw [Nat.cast_succ, Nat.succ_sub hb, pow_succ]
        have hp := (pow_pos hz (b-R)).le
        have hq := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hp
        unfold z at *
        linarith only [hp, hq]
      · rw [Icc_eq_empty_of_lt (show r < b by omega), sum_empty]
        positivity
  have hs : Ioc R r ⊆ Icc R r := fun q hq =>
    mem_Icc.mpr ⟨(mem_Ioc.mp hq).1.le,(mem_Ioc.mp hq).2⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
  apply (aux (r+1) R le_rfl (by omega)).trans
  rw [Nat.sub_self, pow_zero]
  linarith [Nat.cast_nonneg (α := ℝ) R]

theorem exceptions_card {R : ℕ} (hR : 8 ≤ R) (r : ℕ) :
    ((exceptions r R).card : ℝ) ≤
      4480000 * (128*r+1 : ℝ) * (R+33 : ℝ) * (9659067/10000000:ℝ)^R * 2^r := by
  unfold exceptions
  apply (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum fun q hq => stage_card hR (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_bound R r) (by positivity)).trans_eq (by ring)

noncomputable def schedule (r R : ℕ) : Schedule r R where
  target := nextRank R
  ready := Ready R r
  initial := initial R r
  valid q hq := by
    obtain ⟨hl, hu, h, _⟩ := rank_bounds hq
    exact ⟨hl, hu, h⟩
  budget q t hq ht := budget hq ht
  advance q t j hq ht hp hj := advance hq ht hp hj
  bad := exceptions r R
  record q t v hq hr ht hv hu hb := by
    intro n hn
    have hm : v ∈ blocked R q := mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,hu⟩, hb⟩
    exact mem_biUnion.mpr ⟨q, mem_Ioc.mpr ⟨hq, hr⟩, mem_biUnion.mpr ⟨t,
      mem_range.mpr (by omega), mem_biUnion.mpr ⟨v, hm, hn⟩⟩⟩

/-- Target-relative descent with explicit constants on dyadic input intervals. -/
theorem rejected_card (x R : ℕ) (hR : 8 ≤ R) (A : Finset ℕ) :
    ((rejected x R A).card : ℝ) ≤
      8960000 * (128*x+1 : ℝ) * (R+33 : ℝ) * (9659067/10000000 : ℝ)^R * 2^x +
      32 * (128*x+1 : ℝ) * (R+1 : ℝ) * A.card * 2^(x-R) := by
  apply (scheduled_card x R hR A (fun r => schedule r R)
    (4480000 * (R+33:ℝ) * (9659067/10000000:ℝ)^R) (by positivity) (fun r =>
      (exceptions_card hR r).trans_eq (by ring))).trans_eq
  ring

end Collatz.Adaptive
