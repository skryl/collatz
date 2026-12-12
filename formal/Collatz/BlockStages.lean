import Collatz.BlockIteration
import Collatz.BlockWeight

/-!
# Polynomial compression followed by fair pair comparisons

At time t every endpoint is bounded exponentially in t. Allowing 64 t
more bits reduces the expected minimum mass to a constant times the class
count at time t. Bound the charge spread deterministically, then use
the same linear estimate for the final count and weight.
-/

namespace Collatz.Block

private theorem compare_lifts (k D : ℕ) (f g : Family → ℝ)
    (h : ∀ a < 2 ^ k, f (liftFamily k a (initial D 1)) ≤ g (liftFamily k a (initial D 1))) :
    fair advance k f (initial D 1) ≤ fair advance k g (initial D 1) := by
  rw [fair_advance_eq_sum, fair_advance_eq_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun a ha => h a (Finset.mem_range.mp ha))) (by positivity)

private theorem expected_spread (t D : ℕ) :
    fair advance t spread (initial D 1) ≤ t := by
  apply le_trans _ (fair_const advance t (t : ℝ) (initial D 1)).le
  apply compare_lifts
  intro a ha
  have h := (liftFamily_initial_bounds (D := D) ha).1
  unfold spread
  split
  · rename_i hS
    have hs := Finset.sup'_le hS Prod.fst h
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hs)
  · exact Nat.cast_nonneg _

private theorem expected_minMass {m D t : ℕ} (hm : 0 < m)
    (hD : D ≤ 2 ^ (m ^ 2)) (ht : m ^ 2 ≤ t) :
    fair advance (65 * t) minMass (initial D 1) ≤
      33 * fair advance t size (initial D 1) := by
  rw [show 65 * t = t + 64 * t by omega, fair_add, ← fair_mul_left]
  apply compare_lifts
  intro a ha
  let S := liftFamily t a (initial D 1)
  have hx := (liftFamily_initial_bounds (D := D) ha).2
  have hinit : mass 0 S ≤ (4 : ℝ) ^ t * size S := mass_zero_le hm ht hD S hx
  have hr : (31 / 32 : ℝ) ^ (64 * t) * 4 ^ t ≤ 1 := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hdecay : (31 / 32 : ℝ) ^ (64 * t) * mass 0 S ≤ size S := by
    apply (mul_le_mul_of_nonneg_left hinit (by positivity :
      (0 : ℝ) ≤ (31 / 32) ^ (64 * t))).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by exact Nat.cast_nonneg _) hr
  change fair advance (64 * t) minMass S ≤ 33 * size S
  linarith only [fair_minMass_le (64 * t) 0 S, hdecay]

/-- A bound on any cost dominated by a multiple of 1 + size + weight. -/
private theorem expected_cost {m D t : ℕ} {C : ℝ}
    (hm : 0 < m) (hD : D ≤ 2 ^ (m ^ 2)) (ht : m ^ 2 ≤ t)
    (hC : 0 ≤ C) (f : Family → ℝ) (hf : ∀ S, f S ≤ C * (1 + size S + weight S)) :
    fair advance (65 * t) f (initial D 1) ≤
      66 * C * (t + fair advance t size (initial D 1)) := by
  have hsize : fair advance (65 * t) size (initial D 1) ≤ fair advance t size (initial D 1) := by
    rw [show 65 * t = t + 64 * t by omega, fair_add]
    exact fair_mono advance t (fair_size_initial_bound (64 * t)) _
  have hnonneg : 0 ≤ fair advance t size (initial D 1) :=
    fair_nonneg advance t (fun _ => Nat.cast_nonneg _) _
  have ht' : (1 : ℝ) ≤ t := by
    exact_mod_cast (show 1 ≤ t from le_trans (Nat.succ_le_of_lt (by positivity)) ht)
  have hspread := expected_spread (65 * t) D
  push_cast at hspread
  apply (fair_mono advance (65 * t) hf (initial D 1)).trans
  rw [fair_mul_left, fair_add_fun, fair_add_fun, fair_const]
  have hw : fair advance (65 * t) weight (initial D 1) =
      fair advance (65 * t) spread (initial D 1) +
      fair advance (65 * t) minMass (initial D 1) :=
    fair_add_fun advance _ spread minMass _
  rw [hw, mul_comm (66 : ℝ) C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [ht', hsize, hnonneg, hspread, expected_minMass hm hD ht]

private theorem expected_excess :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ S : Family,
      Real.sqrt n * (fair advance n size S - 1) ≤ C * (1 + size S + weight S) := by
  obtain ⟨C, hC, h⟩ := sqrt_fair_size_le_spread
  refine ⟨2 * C, by positivity, ?_⟩
  intro n hn S
  obtain ⟨z, hz⟩ := minMass_approx S
  apply (h n hn S z).trans
  rw [mul_comm (2 : ℝ) C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold weight
  linarith only [hz, spread_nonneg S, (show 0 ≤ size S from Nat.cast_nonneg _)]

/-- A single comparison segment supplies the recurrence used to
lower the polynomial exponent, with an arbitrary final duration n. -/
theorem stage_estimate : StageEstimate := by
  obtain ⟨C, hC, h⟩ := expected_excess
  refine ⟨66 * C, by positivity, ?_⟩
  intro m hm D hD t ht n hn
  have he := expected_cost hm hD ht hC.le
    (fun S => Real.sqrt n * (fair advance n size S - 1)) (h n hn)
  rw [fair_mul_left, fair_sub_fun, fair_const, ← fair_add] at he
  exact he

/-- After four segments, a final comparison controls both the expected
excess count and the expected weight. The remaining duration n is free. -/
theorem stage_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) →
      ∀ n : ℕ, 0 < n →
        let t := 65 * (128 ^ 4 * (64 * m ^ 2))
        Real.sqrt n * (fair advance (t + n) size (initial D 1) - 1) ≤ C * (m : ℝ) ^ 2 ∧
        fair advance (t + n) weight (initial D 1) ≤ C * (m : ℝ) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := stage_estimate
  obtain ⟨B, hB, hb⟩ := fair_weight_le
  obtain ⟨C, hC, hc⟩ := four_stages stage_estimate
  let L : ℝ := 128 ^ 4 * 64
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(A + 66 * B) * (L + C), by positivity, ?_⟩
  intro m hm D hD n hn
  let s := 128 ^ 4 * (64 * m ^ 2)
  have hs : m ^ 2 ≤ s := by
    unfold s
    omega
  have hs' : (s : ℝ) = L * (m : ℝ) ^ 2 := by
    unfold s L
    push_cast
    ring
  have hbase : (s : ℝ) + fair advance s size (initial D 1) ≤ (L + C) * (m : ℝ) ^ 2 := by
    rw [add_mul]
    exact add_le_add hs'.le (hc m hm D hD)
  have hnn : 0 ≤ (L + C) * (m : ℝ) ^ 2 := by positivity
  constructor
  · apply (ha m hm D hD s hs n hn).trans
    apply (mul_le_mul_of_nonneg_left hbase hA.le).trans
    rw [mul_assoc (A + 66 * B)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hnn
  · have hw := expected_cost hm hD hs hB.le (fair advance n weight) (hb n)
    rw [← fair_add] at hw
    apply hw.trans
    apply (mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 66 * B)).trans
    rw [mul_assoc (A + 66 * B)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hnn

end Collatz.Block
