import Collatz.TraceCompressed
import Collatz.DigitParity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds for shortcut images and the compressed trace criterion

Cut after a complete binary period of parity words. At most k steps
per round suffice at input rank k. Each new round shrinks the gap to
the limiting exponent by a factor of 7/20. The weight argument is
adapted from AdaptiveParity, here with a free intermediate rank.
-/

namespace Collatz.Trace

open Finset Filter Topology
open scoped Classical

theorem imageSet_card_le (t M : ℕ) : (imageSet t M).card ≤ M := by
  unfold imageSet
  exact card_image_le.trans (by simp)

/-- A sharpened version of the exponential-weight comparison in AdaptivePower.
The factorization 22500 = 20 * 45 * 25 keeps the integer powers small. -/
private theorem ratio :
    ((1 + 1709000051/1000000000)/(1402309577/1000000000):ℝ) ≤
      (2:ℝ)^(21374/22500:ℝ) := by
  let z : ℝ := (1 + 1709000051/1000000000)/(2*(1402309577/1000000000))
  have hp : 0 < z := by unfold z; norm_num
  have h₁ : z^20 * 2 ≤ 999383894/1000000000 := by unfold z; norm_num
  have h₂ : (999383894/1000000000:ℝ)^45 ≤ 972647724/1000000000 := by norm_num
  have h₃ : (972647724/1000000000:ℝ)^25 * 2^1 < 1 := by norm_num
  have hz : z * (2:ℝ)^(1126/22500:ℝ) < 1 := by
    apply lt_of_pow_lt_pow_left₀ 22500 (by norm_num)
    rw [mul_pow, one_pow, ← Real.rpow_natCast ((2:ℝ)^(1126/22500:ℝ)),
      ← Real.rpow_mul (by norm_num)]
    rw [show (1126/22500:ℝ) * (22500:ℕ) = (1126:ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ = ((z^20 * 2)^45)^25 * 2^1 := by
        rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      _ ≤ (972647724/1000000000:ℝ)^25 * 2^1 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (by positivity) h₁ _).trans h₂) _) (by norm_num)
      _ < _ := h₃
  rw [show (21374/22500:ℝ) = 1-1126/22500 by norm_num, Real.rpow_sub (by norm_num),
    Real.rpow_one]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold z at hz
  linarith only [hz]

private theorem heavy_card (k R s : ℕ) (hr : R ≤ k) (A : Finset ℕ)
    (hA : ∀ n ∈ A, s ≤ n ∧ n < s + 2^k)
    (hB : ∀ n ∈ A, 2^R < 2*3^oddInputs k n) :
    (A.card : ℝ) ≤ 2 * (2:ℝ)^((21374/22500:ℝ)*k + (1/2:ℝ)*(k-R)) := by
  let a : ℝ := 1709000051/1000000000
  let b : ℝ := 1402309577/1000000000
  have ha : 0 < a := by unfold a; norm_num
  have ha' : 3^20 ≤ a^41 := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hb' : b^41 ≤ 2^20 := by unfold b; norm_num
  have hw (x : ℕ) (hx : x ∈ A) : b^R ≤ 2*a^oddInputs k x := by
    have hc := (hB x hx).le
    have hr : (2 : ℝ)^R ≤ 2 * 3 ^ oddInputs k x := by exact_mod_cast hc
    apply le_of_pow_le_pow_left₀ (by decide : 41 ≠ (0:ℕ)) (by positivity)
    calc
      _ = (b^41)^R := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ((2:ℝ)^20)^R := pow_le_pow_left₀ (by positivity) hb' _
      _ = ((2:ℝ)^R)^20 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (2 * (3:ℝ)^(oddInputs k x))^20 := pow_le_pow_left₀ (by positivity) hr _
      _ = 2^20 * ((3:ℝ)^20)^(oddInputs k x) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ 2^41 * (a^41)^(oddInputs k x) :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) ha' _) (by positivity)
          (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have hs : (A.card:ℝ) * b^R ≤ 2 * (1+a)^k := by
    calc
      _ = ∑ _x ∈ A, b^R := by simp
      _ ≤ ∑ x ∈ A, 2 * a^oddInputs k x := sum_le_sum hw
      _ = 2 * ∑ x ∈ A, a^oddInputs k x := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact interval_parity_sum k s A hA a ha.le
  have hb₁ : b ≤ (2:ℝ)^(1/2:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    unfold b
    norm_num
  calc
    _ ≤ 2*(1+a)^k/b^R := (le_div_iff₀ (by positivity)).mpr hs
    _ = 2*(((1+a)/b)^k*b^(k-R)) := by
      rw [div_pow (1+a) b k, pow_sub₀ _ hb.ne' hr]
      field_simp
    _ ≤ 2*(((2:ℝ)^(21374/22500:ℝ))^k*((2:ℝ)^(1/2:ℝ))^(k-R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (show (1+a)/b ≤ _ from ratio) _)
        (pow_le_pow_left₀ hb.le hb₁ _) (by positivity) (by positivity)) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
        ← Real.rpow_add (by norm_num), Nat.cast_sub hr]

private def high (k R : ℕ) : Finset ℕ :=
  (Icc 1 (2^k)).filter fun n => 2^R < shortcut^[k] n

private theorem high_card (k R : ℕ) (hr : R ≤ k) :
    ((high k R).card : ℝ) ≤
      2 * (2:ℝ)^((21374/22500:ℝ)*k + (1/2:ℝ)*(k-R)) := by
  apply heavy_card k R 1 hr
  · intro n hn
    have := mem_Icc.mp (mem_filter.mp hn).1
    omega
  intro n hn
  obtain ⟨hx, ht⟩ := mem_filter.mp hn
  apply ht.trans_le
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  apply (endpoint_scaled k n).trans
  rw [show 2 ^ k * (2 * 3 ^ oddInputs k n) =
    3 ^ oddInputs k n * (2 * 2 ^ k) by ac_rfl]
  exact Nat.mul_le_mul_left _ (by have := (mem_Icc.mp hx).2; omega)

/-- Split at the exact time k. The remaining suffix is common for every
point sent to the lower interval. -/
theorem imageSet_card_split (t k R : ℕ) (hr : R ≤ k) :
    ((imageSet (t+k) (2^k)).card : ℝ) ≤
      2 * (2:ℝ)^((21374/22500:ℝ)*k + (1/2:ℝ)*(k-R)) +
      (imageSet t (2^R)).card := by
  have sub : imageSet (t+k) (2^k) ⊆
      (high k R).image (shortcut^[t+k]) ∪ imageSet t (2^R) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    by_cases h : 2^R < shortcut^[k] n
    · exact mem_union_left _ (mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,h⟩, rfl⟩)
    have hp (j : ℕ) : 0 < shortcut^[j] n := by
      induction j with
      | zero => exact (mem_Icc.mp hn).1
      | succ j ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
    exact mem_union_right _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨hp k, le_of_not_gt h⟩,
      (Function.iterate_add_apply shortcut t k n).symm⟩)
  have hs := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le le_rfl))
  apply (Nat.cast_le (α := ℝ) |>.mpr hs).trans
  rw [Nat.cast_add]
  exact add_le_add (high_card k R hr) le_rfl

private theorem rank_choice (e : ℝ) (he : 0 < e) (hle : e ≤ 1126/22500) (k : ℕ) :
    ∃ R : ℕ, R ≤ k ∧
      (1/2:ℝ)*((k:ℝ)-R) ≤ 7/20*e*k + 1 ∧
      (21374/22500 + e)*R ≤ (21374/22500 + 7/20*e)*k := by
  let R := ⌊(1-7/10*e)*k⌋₊
  have h0 : 0 ≤ (1-7/10*e)*k := mul_nonneg (by linarith) (by positivity)
  have h1 : (R:ℝ) ≤ (1-7/10*e)*k := Nat.floor_le h0
  have h2 : (1-7/10*e)*k < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)
  refine ⟨R, Nat.cast_le (α := ℝ) |>.mp (by linarith), ?_, ?_⟩
  · linarith only [h2]
  · have h4 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (21374/22500:ℝ) + e by positivity)
    have h5 := mul_nonneg he.le h3
    linarith only [h4,h5,h3]

/-- A quantitative tradeoff for every number j of rounds. -/
theorem imageSet_rounds (j k t : ℕ) (ht : j*k ≤ t) :
    ((imageSet t (2^k)).card : ℝ) ≤
      (4*(j:ℝ)+1) * (2:ℝ)^((21374/22500 + 1126/22500 * (7/20:ℝ)^j)*k) := by
  induction j generalizing t k with
  | zero =>
    norm_num
    exact_mod_cast imageSet_card_le t (2^k)
  | succ j ih =>
    let e := (1126/22500:ℝ) * (7/20:ℝ)^j
    have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 7/20) (by norm_num) (n := j)
    obtain ⟨R,hR,h₁,h₂⟩ := rank_choice e (by unfold e; positivity)
      (by unfold e; linarith) k
    rw [Nat.succ_mul] at ht
    have ht' : j*R ≤ t-k :=
      (Nat.mul_le_mul_left j hR).trans (by omega)
    rw [show t=t-k+k by omega]
    apply (imageSet_card_split _ _ R hR).trans
    rw [pow_succ, show (1126/22500:ℝ)*((7/20:ℝ)^j*(7/20)) = 7/20*e by unfold e; ring,
      Nat.cast_succ, show 4*((j:ℝ)+1)+1 = 4+(4*j+1) by ring, add_mul]
    apply add_le_add
    · have hg : (21374/22500:ℝ)*k + 1/2*((k:ℝ)-R) ≤
          (21374/22500 + 7/20*e)*k + 1 := by linarith only [h₁]
      apply (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg)
          (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    · exact (ih R (t-k) ht').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂) (by positivity))

/-- Seven rounds give an explicit exponent less than 0.94999. -/
theorem imageSet_seven (k t : ℕ) (ht : 7*k ≤ t) :
    ((imageSet t (2^k)).card : ℝ) ≤ 29 * (2:ℝ)^((949988/1000000:ℝ)*k) := by
  apply (imageSet_rounds 7 k t ht).trans
  norm_num only [Nat.cast_ofNat, show (4:ℝ)*7+1=29 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by norm_num)

/-- Twelve rounds suffice for an exponent less than 0.949956. -/
theorem imageSet_explicit (k t : ℕ) (ht : 12*k ≤ t) :
    ((imageSet t (2^k)).card : ℝ) ≤ 49 * (2:ℝ)^((94995573/100000000:ℝ)*k) := by
  apply (imageSet_rounds 12 k t ht).trans
  norm_num only [Nat.cast_ofNat, show (4:ℝ)*12+1=49 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by norm_num)

private theorem rounds_for (a : ℝ) (ha : 21374/22500 < a) :
    ∃ j : ℕ, (21374/22500:ℝ) + 1126/22500 * (7/20:ℝ)^j < a ∧ 0 < j := by
  have hh : Tendsto (fun n : ℕ =>
      (21374/22500:ℝ) + 1126/22500 * (7/20:ℝ)^n)
      atTop (𝓝 (21374/22500:ℝ)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 7/20) (by norm_num)
    simpa using (hp.const_mul (1126/22500:ℝ)).const_add (21374/22500:ℝ)
  obtain ⟨j,hj,hj'⟩ := ((hh.eventually (gt_mem_nhds ha)).and
    (eventually_gt_atTop (0:ℕ))).exists
  exact ⟨j,hj,hj'⟩

/-- Every exponent above 21374/22500 is available at a linear time. -/
theorem imageSet_exponent (a : ℝ) (ha : 21374/22500 < a) :
    ∃ c : ℕ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ k t : ℕ, c*k ≤ t →
      ((imageSet t (2^k)).card : ℝ) ≤ K * (2:ℝ)^(a*k) := by
  obtain ⟨j,hj,hj'⟩ := rounds_for a ha
  refine ⟨j, hj', 4*j+1, by positivity, fun k t ht =>
    (imageSet_rounds j k t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hj.le (by positivity))) (by positivity)

/-- A single finite budget covers both the number of retained values in
an octave and the depth for every ceiling in that octave. -/
def octaveBudget (L : ℕ → ℕ) (k : ℕ) : ℕ :=
  (imageSet (L k) (2^(k+2))).card + L k * Nat.sqrt (2^(k+1))

theorem retainedValues_le_budget (L : ℕ → ℕ) (k : ℕ) :
    (retainedValues L k).card ≤ octaveBudget L k :=
  retainedValues_card _ _

theorem compressedDepth_le_budget (L : ℕ → ℕ) (M : ℕ) :
    compressedDepth (L M.log2) M ≤ octaveBudget L M.log2 := by
  have hM : M ≤ 2^(M.log2+2) := by
    by_cases h : M = 0
    · rw [h]; exact Nat.zero_le _
    have ht := (Nat.log2_lt h).mp (Nat.lt_succ_self M.log2)
    exact ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsub : imageSet (L M.log2) M ⊆ imageSet (L M.log2) (2^(M.log2+2)) :=
    image_subset_image (Icc_subset_Icc le_rfl hM)
  have hs : 1 ≤ Nat.sqrt (2^(M.log2+1)) := by
    rw [Nat.le_sqrt', one_pow]
    exact Nat.one_le_pow _ _ (by decide)
  apply (compressedDepth_le_image _ _).trans
  rw [add_comm]
  exact Nat.add_le_add (card_le_card hsub) (Nat.le_mul_of_pos_right _ hs)

theorem sqrt_rank (k : ℕ) :
    (Nat.sqrt (2^(k+1)):ℝ) ≤ (2:ℝ)^((1/2:ℝ)*k + 1) := by
  have h : ((Nat.sqrt (2^(k+1)):ℝ))^2 ≤ (2:ℝ)^(k+1) := by
    exact_mod_cast (Nat.le_sqrt'.mp (le_refl (Nat.sqrt (2^(k+1)))))
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

private theorem rank_linear (k : ℕ) :
    (k:ℝ) + 2 ≤ 4 * (2:ℝ)^((1/3:ℝ)*k) := by
  have h : (1:ℝ)+1/4 ≤ (2:ℝ)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  rw [Real.rpow_mul_natCast (by norm_num)]
  have hh := (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4) k).trans
    (pow_le_pow_left₀ (by norm_num) h k)
  linarith only [hh]

/-- Both the number of candidate tests and each test's depth obey the
same quantitative bound, with a common explicit constant. -/
theorem octaveBudget_rounds (j k : ℕ) :
    (octaveBudget (fun i => j*(i+2)) k : ℝ) ≤
      (24*(j:ℝ)+4) * (2:ℝ)^((21374/22500 + 1126/22500 * (7/20:ℝ)^j)*k) := by
  let a := (21374/22500:ℝ) + 1126/22500 * (7/20:ℝ)^j
  have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 7/20) (by norm_num) (n := j)
  have ha : a ≤ 1 := by unfold a; linarith
  have ha' : 5/6 ≤ a := by
    have h : 0 ≤ (7/20:ℝ)^j := by positivity
    unfold a
    linarith
  have hs : (2:ℝ)^((1/3:ℝ)*k + ((1/2:ℝ)*k+1)) ≤ 2^(a*k)*2 := by
    have hg : (1/3:ℝ)*k + ((1/2:ℝ)*k+1) ≤ a*k+1 := by
      linarith only [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) k)]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg).trans_eq
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  unfold octaveBudget
  push_cast
  rw [show 24*(j:ℝ)+4=(4*j+1)*4+j*8 by ring, add_mul]
  apply add_le_add
  · apply (imageSet_rounds j (k+2) _ le_rfl).trans
    push_cast
    have hg : (2:ℝ)^(a*((k:ℝ)+2)) ≤ 2^(a*k+2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*(j:ℝ)+1)).trans_eq
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    unfold a
    ring
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left (rank_linear k) (Nat.cast_nonneg j))
      (sqrt_rank k) (Nat.cast_nonneg _) (by positivity)).trans
    rw [← mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num)]
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (j:ℝ)*4)).trans_eq
    unfold a
    ring

theorem octaveBudget_explicit (k : ℕ) :
    (octaveBudget (fun i => 12*(i+2)) k : ℝ) ≤
      292 * (2:ℝ)^((94995573/100000000:ℝ)*k) := by
  apply (octaveBudget_rounds 12 k).trans
  norm_num only [Nat.cast_ofNat, show (24:ℝ)*12+4=292 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by norm_num)

/-- The paper schedule fits an explicit budget with exponent 0.949955556. -/
theorem octaveBudget_eighteen (k : ℕ) :
    (octaveBudget (fun i => 18*(i+2)) k : ℝ) ≤
      436 * (2:ℝ)^((949955556/1000000000:ℝ)*k) := by
  apply (octaveBudget_rounds 18 k).trans
  norm_num only [Nat.cast_ofNat, show (24:ℝ)*18+4=436 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by norm_num)

/-- All admissible exponents apply to both resources of the trace test. -/
theorem octaveBudget_exponent (a : ℝ) (ha : 21374/22500 < a) :
    ∃ c : ℕ, 0 < c ∧ ∀ k : ℕ,
      (octaveBudget (fun i => c*(i+2)) k : ℝ) ≤ (24*c+4) * (2:ℝ)^(a*k) := by
  obtain ⟨j,hj,hj'⟩ := rounds_for a ha
  refine ⟨j, hj', fun k => (octaveBudget_rounds j k).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hj.le (by positivity))) (by positivity)

/-! ## Arbitrary translated intervals, retaining the odd count -/

/-- Both the endpoint and the number of odd inputs at time t. -/
def jointImage (t s k : ℕ) : Finset (ℕ × ℕ) :=
  (Ico s (s + 2^k)).image (fun n => (shortcut^[t] n, oddInputs t n))

def lightImage (t s k R : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico s (s + 2^k)).filter fun n => 2*3^oddInputs k n ≤ 2^R).image
    (fun n => (shortcut^[k+t] n, oddInputs (k+t) n))

private theorem light_locate (k R s q n : ℕ) (hn : n ∈ Ico s (s+2^k))
    (he : oddInputs k n = q) (hq : 2*3^q ≤ 2^R) :
    shortcut^[k] n ∈ Ico (((3^q*s + 2^k - 1)/2^k)) (((3^q*s + 2^k - 1)/2^k) + 2^R) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have ha := Digit.homogeneous_le k n
  have hb := endpoint_scaled k n
  rw [he] at ha hb
  have hz := Nat.two_pow_pos k
  have hc := Nat.mod_add_div (3^q*s+2^k-1) (2^k)
  have hd := Nat.mod_lt (3^q*s+2^k-1) hz
  apply mem_Ico.mpr
  constructor
  · have hh := (Nat.mul_le_mul_left _ hl).trans ha
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hz, Nat.succ_mul, Nat.mul_comm _ (2^k)]
    omega
  · have hw : 3^q * (n+2^k) < 3^q * (s+2*2^k) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [mul_add (3^q) s, show 3^q * (2 * 2^k) = 2^k * (2 * 3^q) by ac_rfl] at hw
    refine Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (hb.trans_lt hw) ?_)
    rw [mul_add]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hq)

private theorem one_charge {R p q : ℕ}
    (hp₁ : 2^R < 2*3^p)
    (hq₂ : 2*3^q ≤ 2^(R+1)) : q ≤ p := by
  by_contra! h
  have hw := Nat.pow_le_pow_right (n := 3) (by decide) h
  rw [pow_succ] at hw hq₂
  omega

private theorem light_step (t s k R : ℕ) :
    ∃ u : ℕ, (lightImage t s k (R+1)).card ≤
      (lightImage t s k R).card + (jointImage t u (R+1)).card := by
  by_cases h : ∃ q : ℕ, 2^R < 2*3^q ∧ 2*3^q ≤ 2^(R+1)
  · obtain ⟨q,hq₁,hq₂⟩ := h
    let u := (3^q*s+2^k-1)/2^k
    let f := fun p : ℕ × ℕ => (p.1, q+p.2)
    refine ⟨u, ?_⟩
    have sub : lightImage t s k (R+1) ⊆
        lightImage t s k R ∪ (jointImage t u (R+1)).image f := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      obtain ⟨hn,hp₂⟩ := mem_filter.mp hn
      by_cases hp : 2*3^oddInputs k n ≤ 2^R
      · exact mem_union_left _ (mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,hp⟩, rfl⟩)
      have he : oddInputs k n = q :=
        le_antisymm (one_charge hq₁ hp₂) (one_charge (Nat.lt_of_not_ge hp) hq₂)
      apply mem_union_right
      refine mem_image.mpr ⟨(shortcut^[t] (shortcut^[k] n), oddInputs t (shortcut^[k] n)), ?_, ?_⟩
      · exact mem_image.mpr ⟨_, light_locate k (R+1) s q n hn he hq₂, rfl⟩
      · simp only [f, oddInputs_add_steps, he]
        rw [Nat.add_comm k t, Function.iterate_add_apply]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le))
  · refine ⟨0, le_trans (card_le_card ?_) (Nat.le_add_right _ _)⟩
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn, le_of_not_gt fun h' =>
      h ⟨_,h',hp⟩⟩, rfl⟩

/-- At most one possible charge lies in each dyadic range. Hence the
cost of all the charges is a geometric sum with absolute multiplier. -/
theorem light_bound {K a : ℝ} (hK : 0 < K) (ha : 1/2 ≤ a)
    {t s k R : ℕ}
    (h : ∀ i ≤ R, ∀ u, ((jointImage t u i).card:ℝ) ≤ K * (2:ℝ)^(a*i)) :
    ((lightImage t s k R).card : ℝ) ≤ 4*K * (2:ℝ)^(a*R) := by
  induction R with
  | zero =>
    have he : lightImage t s k 0 = ∅ := by
      ext y
      constructor
      · intro hy
        obtain ⟨n,hn,_⟩ := mem_image.mp hy
        have hp := (mem_filter.mp hn).2
        have : 0 < 3^oddInputs k n := by positivity
        rw [pow_zero] at hp
        omega
      · simp
    rw [he, card_empty, Nat.cast_zero]
    positivity
  | succ R ih =>
    obtain ⟨u,hu⟩ := light_step t s k R
    apply (Nat.cast_le (α := ℝ) |>.mpr hu).trans
    rw [Nat.cast_add]
    apply (add_le_add (ih fun i hi => h i (Nat.le_succ_of_le hi)) (h _ le_rfl u)).trans
    have ht : (4/3:ℝ) ≤ 2^a := by
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) ha)
      apply le_of_sq_le_sq _ (by positivity)
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    rw [Nat.cast_succ, mul_add a, mul_one, Real.rpow_add (by norm_num)]
    have hh := mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ K*(2:ℝ)^(a*R))
    linarith only [hh]

theorem joint_split_count (t s k R : ℕ) :
    ((jointImage (k+t) s k).card : ℝ) ≤
      ((Ico s (s+2^k)).filter fun n => 2^R < 2*3^oddInputs k n).card +
      (lightImage t s k R).card := by
  let A := (Ico s (s+2^k)).filter fun n => 2^R < 2*3^oddInputs k n
  have sub : jointImage (k+t) s k ⊆
      A.image (fun n => (shortcut^[k+t] n, oddInputs (k+t) n)) ∪ lightImage t s k R := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    rcases lt_or_ge (2^R) (2*3^oddInputs k n) with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,h⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,h⟩,rfl⟩)
  have hs := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le le_rfl))
  apply (Nat.cast_le (α := ℝ) |>.mpr hs).trans
  rw [Nat.cast_add]

private theorem joint_split (t s k R : ℕ) (hr : R ≤ k) :
    ((jointImage (k+t) s k).card : ℝ) ≤
      2 * (2:ℝ)^((21374/22500:ℝ)*k + (1/2:ℝ)*(k-R)) +
      (lightImage t s k R).card := by
  apply (joint_split_count t s k R).trans
  exact add_le_add (heavy_card k R s hr _ (fun _ hn => mem_Ico.mp (mem_filter.mp hn).1)
    (fun _ hn => (mem_filter.mp hn).2)) le_rfl

/-- Uniform in the left endpoint and with the exact total odd count as
a second label, without a polynomial factor in k. -/
theorem jointImage_rounds (j s k t : ℕ) (ht : j*k ≤ t) :
    ((jointImage t s k).card : ℝ) ≤
      (8:ℝ)^j * (2:ℝ)^((21374/22500 + 1126/22500 * (7/20:ℝ)^j)*k) := by
  induction j generalizing s t k with
  | zero =>
    have hh : (jointImage t s k).card ≤ 2^k :=
      card_image_le.trans (by simp)
    norm_num
    exact_mod_cast hh
  | succ j ih =>
    let e := (1126/22500:ℝ) * (7/20:ℝ)^j
    have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 7/20) (by norm_num) (n := j)
    obtain ⟨R,hR,h₁,h₂⟩ := rank_choice e (by unfold e; positivity)
      (by unfold e; linarith) k
    rw [Nat.succ_mul] at ht
    have hl : ((lightImage (t-k) s k R).card : ℝ) ≤
        4*(8:ℝ)^j * (2:ℝ)^((21374/22500+e)*R) := by
      have he : 0 < e := by unfold e; positivity
      apply light_bound (by positivity) (by linarith only [he])
      intro i hi u
      exact ih u i (t-k) ((Nat.mul_le_mul_left j (hi.trans hR)).trans (by omega))
    rw [show t=k+(t-k) by omega]
    apply (joint_split _ _ _ R hR).trans
    rw [pow_succ (7/20:ℝ), show (1126/22500:ℝ)*((7/20:ℝ)^j*(7/20)) =
      7/20*e by unfold e; ring]
    have hsum : 4 + 4*(8:ℝ)^j ≤ 8^(j+1) := by
      rw [pow_succ]
      linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := j)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hsum (by positivity))
    rw [add_mul]
    apply add_le_add
    · have hg : (21374/22500:ℝ)*k + 1/2*((k:ℝ)-R) ≤
          (21374/22500 + 7/20*e)*k + 1 := by linarith only [h₁]
      apply (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg)
          (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    · exact hl.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂) (by positivity))

theorem jointImage_exponent (a : ℝ) (ha : 21374/22500 < a) :
    ∃ c : ℕ, 0 < c ∧ ∀ s k t : ℕ, c*k ≤ t →
      ((jointImage t s k).card : ℝ) ≤ (8:ℝ)^c * (2:ℝ)^(a*k) := by
  obtain ⟨j,hj,hj'⟩ := rounds_for a ha
  refine ⟨j,hj', fun s k t ht => (jointImage_rounds j s k t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hj.le (by positivity))) (by positivity)

theorem jointImage_explicit (s k t : ℕ) (ht : 12*k ≤ t) :
    ((jointImage t s k).card : ℝ) ≤
      (8:ℝ)^12 * (2:ℝ)^((94995573/100000000:ℝ)*k) := by
  apply (jointImage_rounds 12 s k t ht).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by norm_num)

/-- A simple shortcut segment has at most this many visits to any
translated interval, allowing t final steps that could leave the segment. -/
theorem simple_visits (x L t s k : ℕ)
    (hs : Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L}) :
    ((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card ≤
      (jointImage t s k).card + t := by
  let A := (range (L-t)).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)
  have hsub : (range L).filter (fun i => shortcut^[i] x ∈ Ico s (s+2^k)) ⊆
      A ∪ Ico (L-t) L := by
    intro i hi
    obtain ⟨hi, hx⟩ := mem_filter.mp hi
    rcases lt_or_ge i (L-t) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,hx⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨h,mem_range.mp hi⟩)
  have hb : (Ico (L-t) L).card ≤ t := by rw [Nat.card_Ico]; omega
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ hb
  let f := fun i : ℕ => (shortcut^[t] (shortcut^[i] x), oddInputs t (shortcut^[i] x))
  apply card_le_card_of_injOn f
  · exact fun i hi => mem_image.mpr ⟨_,(mem_filter.mp hi).2,rfl⟩
  · intro i hi j hj he
    have h₁ := mem_range.mp (mem_filter.mp hi).1
    have h₂ := mem_range.mp (mem_filter.mp hj).1
    have he' := congrArg Prod.fst he
    change shortcut^[t] (shortcut^[i] x) = shortcut^[t] (shortcut^[j] x) at he'
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at he'
    exact Nat.add_left_cancel (hs (show t+i < L by omega) (show t+j < L by omega) he')

theorem simple_visits_explicit (x L s k : ℕ)
    (hs : Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L}) :
    (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
      (8:ℝ)^12 * (2:ℝ)^((94995573/100000000:ℝ)*k) + 12*k := by
  apply (Nat.cast_le (α := ℝ) |>.mpr (simple_visits x L (12*k) s k hs)).trans
  push_cast
  exact add_le_add (jointImage_explicit _ _ _ le_rfl) le_rfl

end Collatz.Trace
