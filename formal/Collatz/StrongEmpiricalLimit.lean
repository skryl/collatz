import Collatz.StrongTransferPowers

/-!
# Limits of empirical moments under a geometric list bound

Approximation uses increasing finite lists of labels. The proof is uniform
in the size of the sample, including samples smaller than the cutoff.
-/

namespace Collatz.Barrier.Empirical

open Finset Filter Topology
open scoped Classical

variable {S : ℕ → Finset ℕ} {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ}

private theorem telescope {q K : ℝ} (hq : 0 < q) (hu : q < 1) (hK : 0 < K)
    {f : ℕ → ℝ} (h : ∀ R ≥ 8, (∑ i ∈ S (R+1), f i) ≤ (∑ i ∈ S R, f i) + K*q^R)
    (m R : ℕ) (hR : 8 ≤ R) :
    (∑ i ∈ S (R+m), f i) ≤ (∑ i ∈ S R, f i) + K / (1-q) * q^R := by
  have h₁ : 0 < 1-q := sub_pos.mpr hu
  induction m generalizing R with
  | zero => exact le_add_of_nonneg_right (by positivity)
  | succ m ih =>
    rw [show R + (m+1) = R+1+m by omega]
    apply (ih (R+1) (by omega)).trans
    apply (add_le_add (h R hR) le_rfl).trans_eq
    rw [pow_succ]
    field_simp
    ring

theorem limit_of_steps (hu : ∀ N i, 0 ≤ u N i)
    (hc : ∀ N q i, i ∉ S (q+N) → u N i = 0)
    (hl : ∀ i, Tendsto (fun N => u N i) atTop (𝓝 (a i)))
    (ha : Summable a)
    {q K : ℝ} (hq : 0 < q) (hq' : q < 1) (hK : 0 < K)
    (h : ∀ N : ℕ, ∀ R ≥ 8, (∑ i ∈ S (R+1), u N i) ≤ (∑ i ∈ S R, u N i) + K*q^R) :
    Tendsto (fun N => ∑' i, u N i) atTop (𝓝 (∑' i, a i)) := by
  have ht (F : Finset ℕ) : Tendsto (fun N => ∑ i ∈ F, u N i) atTop (𝓝 (∑ i ∈ F, a i)) :=
    tendsto_finsetSum F (fun i _ => hl i)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨F,hF⟩ := (ha.hasSum.eventually (lt_mem_nhds hb)).exists
    filter_upwards [(ht F).eventually (lt_mem_nhds hF)] with N hN
    refine lt_of_lt_of_le hN ?_
    rw [tsum_eq_sum (s := F ∪ S (0+N)) (fun i hi => hc N 0 i
      (fun h => hi (mem_union_right _ h)))]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => hu N i)
  intro b hb
  have hw : Tendsto (fun R : ℕ => (∑' i, a i) + K / (1-q) * q^R) atTop
      (𝓝 (∑' i, a i)) := by
    simpa using tendsto_const_nhds (x := (∑' i, a i)) |>.add
      ((tendsto_const_nhds (x := K/(1-q))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'))
  obtain ⟨R,hR,hb'⟩ := ((eventually_ge_atTop (8:ℕ)).and (hw.eventually (gt_mem_nhds hb))).exists
  have h₁ : (∑ i ∈ S R, a i) + K / (1-q) * q^R < b :=
    lt_of_le_of_lt (add_le_add (ha.sum_le_tsum _ (fun i _ =>
      ge_of_tendsto' (hl i) fun N => hu N i)) le_rfl) hb'
  filter_upwards [((ht (S R)).add_const (K / (1-q) * q^R)).eventually (gt_mem_nhds h₁)] with N hN
  rw [tsum_eq_sum (s := S (R+N)) (hc N R)]
  exact lt_of_le_of_lt (telescope hq hq' hK (h N) N R hR) hN

end Collatz.Barrier.Empirical
