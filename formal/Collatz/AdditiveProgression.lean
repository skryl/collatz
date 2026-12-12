import Collatz.AdditiveTriple

/-!
# Fourier cancellation in moving residue classes

A normalized Parseval identity on the residue classes gives one finite
estimate for all moduli. The error is measured against the full interval
length. At fixed modulus it also gives the limiting mean on each class.
-/

namespace Collatz.Additive

open Finset Filter Topology

noncomputable section

/-- The sum on one residue class inside the initial interval. -/
def progression (N m : ℕ) (f : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ n ∈ range N, if n % m = r then f n else 0

private theorem progression_eval (N m : ℕ) (hm : 0 < m)
    (f : ℕ → ℂ) (z : ℂ) (hz : z^m = 1) :
    (∑ r ∈ range m, progression N m f r * z^r) =
      ∑ n ∈ range N, f n * z^n := by
  simp only [progression, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have hn : n % m ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
  have hp : z^(n%m) = z^n := calc
    _ = z^(n%m + m*(n/m)) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
    _ = z^n := by rw [Nat.mod_add_div]
  simp [hn, hp]

/-- A single Fourier bound controls the total squared size over all
residues. The modulus may be greater than the length. -/
theorem progression_energy (N m : ℕ) (hm : 0 < m) (f : ℕ → ℂ) {U : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ U) :
    ∑ r ∈ range m, ‖progression N m f r‖^2 ≤ U^2 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  rw [← parseval m _ hζ le_rfl]
  calc
    _ ≤ ∑ _l ∈ range m, U^2 := by
      refine sum_le_sum fun l _ => ?_
      have hp : (ζ^l)^m = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
      rw [progression_eval N m hm f _ hp]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf _ (by
        rw [norm_pow, hζ.norm'_eq_one hm.ne', one_pow])) _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The same estimate holds with an additional arbitrary common
oscillation inside every class. -/
theorem progression_twisted (N m : ℕ) (hm : 0 < m) (f : ℕ → ℂ) {U : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ U)
    (w : ℂ) (hw : ‖w‖ = 1) :
    ∑ r ∈ range m, ‖progression N m (fun n => f n * w^n) r‖^2 ≤ U^2 := by
  apply progression_energy N m hm
  intro z hz
  simpa only [mul_pow, mul_assoc] using hf (w*z) (by rw [norm_mul, hw, hz, mul_one])

/-- Pointwise consequence of the squared estimate. -/
theorem progression_bound (N m r : ℕ) (hm : 0 < m) (hr : r < m)
    (f : ℕ → ℂ) {U : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ U) :
    ‖progression N m f r‖ ≤ U := by
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans (hf 1 norm_one))
  exact (single_le_sum (f := fun a => ‖progression N m f a‖^2)
    (fun a _ => sq_nonneg _) (mem_range.mpr hr)).trans (progression_energy N m hm f hf)

/-- Uniform cancellation transfers to any single moving progression.
Both the modulus and the residue may depend on the interval length. -/
theorem progression_uniform (f : ℕ → ℂ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ ε*N) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m r : ℕ, 0 < m → r < m →
      ‖∑ n ∈ range N, if n % m = r then f n else 0‖ ≤ ε*N := by
  intro ε he
  obtain ⟨N₀,h₀⟩ := hf ε he
  exact ⟨N₀,fun N hN m r hm hr => progression_bound N m r hm hr f (h₀ N hN)⟩

/-- Complete periods in residue form or progression form give the same sum. -/
theorem progression_complete (m r : ℕ) (hr : r < m) (f : ℕ → ℂ) (K : ℕ) :
    progression (m*K) m f r = ∑ n ∈ range K, f (m*n+r) := by
  induction K with
  | zero => simp [progression]
  | succ K ih =>
    unfold progression at *
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    have hp (j : ℕ) (hj : j < m) : (m*K+j)%m = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · rw [hp r hr, ite_eq_left rfl]
    intro j hj hne
    rw [hp j (mem_range.mp hj), ite_eq_right hne]

/-- At fixed modulus the centered progression *mean* tends to zero. -/
theorem progression_limit (f : ℕ → ℂ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ ε*N)
    (m r : ℕ) (hr : r < m) :
    Tendsto (fun K : ℕ => (∑ n ∈ range K, f (m*n+r)) / K) atTop (𝓝 0) := by
  have hm : 0 < m := by omega
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N₀,h₀⟩ := hf ((ε/2)/m) (by positivity)
  filter_upwards [eventually_ge_atTop (N₀+1)] with K hK
  have hk : 0 < K := by omega
  have hn : N₀ ≤ m*K := (show N₀ ≤ K by omega).trans (Nat.le_mul_of_pos_left K hm)
  rw [dist_zero_right, norm_div, Complex.norm_natCast, ← progression_complete m r hr f]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
  refine (progression_bound _ _ _ hm hr f (h₀ _ hn)).trans_eq ?_
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

/-- Uniformity persists on every subprogression, even with a unit
frequency chosen independently for that progression. The error is
relative to the ambient length, which need not equal the last index. -/
theorem progression_interval (f : ℕ → ℂ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ ε*N) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L H : ℕ, L ≤ H → H ≤ N →
      ∀ m r : ℕ, 0 < m → r < m → ∀ w : ℂ, ‖w‖ = 1 →
      ‖∑ n ∈ Ico L H, if n % m = r then f n * w^n else 0‖ ≤ ε*N := by
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := hf (ε/2) hp
  obtain ⟨N₀,h₀⟩ := exists_nat_gt ((∑ n ∈ range M, ‖f n‖) / (ε/2))
  refine ⟨N₀, ?_⟩
  intro N hN L H hl hh m r hm hr w hw
  have bound (K : ℕ) (hk : K ≤ N) :
      ‖progression K m (fun n => f n * w^n) r‖ ≤ ε/2*N := by
    apply progression_bound _ _ _ hm hr
    intro z hz
    simp only [mul_assoc, ← mul_pow]
    have hwz : ‖w*z‖ = 1 := by rw [norm_mul, hw, hz, one_mul]
    by_cases h : M ≤ K
    · exact (hM K h _ hwz).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hp.le)
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, hw, hz, norm_pow, one_pow, mul_one]
    apply (sum_le_sum_of_subset_of_nonneg (range_mono (le_of_not_ge h))
      (fun n _ _ => norm_nonneg (f n))).trans
    rw [mul_comm, ← div_le_iff₀ hp]
    exact h₀.le.trans (Nat.cast_le.mpr hN)
  rw [sum_Ico_eq_sub _ hl]
  refine (norm_sub_le _ _).trans ((add_le_add (bound H hh) (bound L (hl.trans hh))).trans_eq ?_)
  ring

end
end Collatz.Additive
