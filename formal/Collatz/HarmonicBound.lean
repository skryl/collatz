import Collatz.HarmonicIdentity

/-!
# The lower and upper harmonic bias in terms of the failure density
-/

namespace Collatz.Harmonic

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

open Collatz.Passage

theorem hit_limit {n : ℕ} (hn : Reaches n) :
    Tendsto (fun m => f m n) atTop (𝓝 0) := by
  have ht := swap n
  have hh : Tendsto (fun m => rep m n) atTop (𝓝 0) := by
    simp only [rep,(Branch.least_one n).mpr hn,f]
    refine squeeze_zero (fun m => div_nonneg (Bias.excess_one m).1 (by positivity))
      (fun m => div_le_div_of_nonneg_right (Bias.excess_one m).2 (by positivity))
      (tendsto_const_div_atTop_nhds_zero_nat 1)
  simpa only [sub_add_cancel,zero_add] using ht.add hh

private noncomputable def e (r : ℝ) (n : ℕ) := r + if n = 0 then 1 else 0

theorem individual (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, flag Fails n / 4 - e r n ≤ f m n ∧ f m n ≤ flag Fails n + e r n := by
  by_cases hz : n = 0
  · filter_upwards with m
    have hb := abs_le.mp (f_bound m n)
    rw [hz] at *
    simp only [flag,lt_self_iff_false,false_and,ite_false,e,ite_true]
    constructor <;> linarith only [hb.1,hb.2,hr]
  have hp := Nat.pos_of_ne_zero hz
  by_cases hf : Fails n
  · have hlim := tendsto_const_div_atTop_nhds_zero_nat (5 * (bits n:ℝ))
    filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds hr)] with m hm h
    have hu := (abs_le.mp (f_bound m n)).2
    have h₁ := Bias.excess_fail m n hp hf
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    simp only [flag,hp,hf,and_self,ite_true,e,hz,ite_false,add_zero]
    constructor
    · rw [f,le_div_iff₀ hm']
      linarith only [h₁,(div_lt_iff₀ hm').mp h,mul_pos hr hm']
    · linarith only [hu,hr]
  · filter_upwards [(hit_limit (not_not.mp hf)).eventually (lt_mem_nhds (neg_neg_of_pos hr)),
      (hit_limit (not_not.mp hf)).eventually (gt_mem_nhds hr)] with m hl hu
    simp only [flag,hf,and_false,ite_false,e,hz,zero_div,zero_add,zero_sub,add_zero]
    exact ⟨hl.le,hu.le⟩

private theorem finite_bound (A : ℕ) (ha : 0 < A) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      avg A (flag Fails) / 4 - (r + 1/A) ≤ avg A (f m) ∧
      avg A (f m) ≤ avg A (flag Fails) + (r + 1/A) := by
  have ha' : (0:ℝ) < A := Nat.cast_pos.mpr ha
  have he : (∑ n ∈ range A, e r n) = (A:ℝ)*r + 1 := by
    simp [e,sum_add_distrib,ha]
  have hh : ∀ᶠ m : ℕ in atTop, ∀ n ∈ range A,
      flag Fails n / 4 - e r n ≤ f m n ∧ f m n ≤ flag Fails n + e r n :=
    (eventually_all_finset _).mpr fun n _ => individual n r hr
  filter_upwards [hh] with m hm
  have h₁ := sum_le_sum (s := range A) fun n hn => (hm n hn).1
  have h₂ := sum_le_sum (s := range A) fun n hn => (hm n hn).2
  rw [sum_sub_distrib,← Finset.sum_div,he] at h₁
  rw [sum_add_distrib,he] at h₂
  unfold avg
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h₁ ha'.le)
    field_simp
  · refine le_trans (div_le_div_of_nonneg_right h₂ ha'.le) (le_of_eq ?_)
    field_simp

private theorem lower_scale {h : ℝ} (hd : HasDensity Reaches h) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      (1-h)/4-r ≤ avg A (f m) ∧ avg A (f m) ≤ 1-h+r := by
  have hp := (density_iff Fails (1-h)).mp hd.compl
  have hh := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  filter_upwards [eventually_gt_atTop 0,hp.eventually (lt_mem_nhds
    (by linarith : 1-h-r/3 < 1-h)), hp.eventually (gt_mem_nhds
    (by linarith : 1-h < 1-h+r/3)),hh.eventually (gt_mem_nhds (by positivity : 0 < r/3))]
    with A ha hl hu hA
  filter_upwards [finite_bound A ha _ (by positivity : 0 < r/3)] with m hm
  constructor <;> linarith only [hm.1,hm.2,hl,hu,hA,hr]

theorem bounds {h : ℝ} (hd : HasDensity Reaches h) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, bias m ∈
      Set.Icc (constant * (1-h)/4 - ε) (constant * (1-h) + ε) := by
  have hc := constant_pos
  let r := (ε/2)/constant
  have hr : 0 < r := by unfold r; positivity
  have hr' : constant*r = ε/2 := mul_div_cancel₀ _ hc.ne'
  obtain ⟨A,hA,hu⟩ := ((fixed_prefix _ (half_pos he)).and (lower_scale hd r hr)).exists
  filter_upwards [hA,hu] with m hm hmu
  rw [abs_le] at hm
  constructor
  · linarith only [hr',hm.1,mul_le_mul_of_nonneg_left hmu.1 hc.le]
  · linarith only [hr',hm.2,mul_le_mul_of_nonneg_left hmu.2 hc.le]

theorem zero_of_conjecture (hc : Conjecture) : Tendsto bias atTop (𝓝 0) := by
  obtain ⟨h,_,_,he,hd,_⟩ := subcritical_coverage
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [bounds hd _ (half_pos hε)] with m hm
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [he.mpr hc,sub_self,mul_zero] at hm
  constructor <;> linarith only [hm.1,hm.2,hε]

/-- If there is even one failing start, every sufficiently late bit
has a uniformly positive excess under harmonic sampling. -/
theorem positive_of_fails {n : ℕ} (hn : 0 < n) (hf : Fails n) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in atTop, r ≤ bias m := by
  obtain ⟨h,_,_,_,hd,_⟩ := subcritical_coverage
  have hp := hd.compl.pos (failure_positive_density hn hf)
  have hc := constant_pos
  have he : 0 < constant * (1-h)/8 := by positivity
  refine ⟨_,he,?_⟩
  filter_upwards [bounds hd _ he] with m hm
  linarith only [hm.1]

theorem sparse_iff :
    (∀ r : ℝ, 0 < r → ∃ᶠ m in atTop, bias m < r) ↔ Conjecture := by
  constructor
  · intro hs n hn
    by_contra hf
    obtain ⟨r,hr,he⟩ := positive_of_fails hn hf
    obtain ⟨_,hl,hu⟩ := ((hs r hr).and_eventually he).exists
    exact hl.not_ge hu
  exact fun hc _ hr => ((zero_of_conjecture hc).eventually (gt_mem_nhds hr)).frequently

theorem zero_iff : Tendsto bias atTop (𝓝 0) ↔ Conjecture :=
  ⟨fun h => sparse_iff.mp (fun _ hr => (h.eventually (gt_mem_nhds hr)).frequently),
    zero_of_conjecture⟩

/-- A countable set of strict harmonic comparisons is sufficient. -/
theorem comparison_iff :
    (∀ d K : ℕ, ∃ m ≥ K, 0 < m ∧ (d:ℝ) * (∑ n ∈ Icc 1 (2^m), sign m n / n) < m) ↔
    Conjecture := by
  have hiff (m d : ℕ) (hm : 0 < m) :
      (d:ℝ) * (∑ n ∈ Icc 1 (2^m), sign m n / n) < m ↔ d * bias m < 1 := by
    rw [bias, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ)<m),one_mul]
  constructor
  · intro hs
    apply sparse_iff.mp
    intro r hr
    obtain ⟨d,hd⟩ := exists_nat_gt (1/r)
    have hp : 0 < (d:ℝ) := lt_trans (by positivity) hd
    apply frequently_atTop.mpr
    intro K
    obtain ⟨m,hK,hm,he⟩ := hs d K
    exact ⟨m,hK,lt_of_mul_lt_mul_left (((hiff m d hm).mp he).trans
      ((div_lt_iff₀ hr).mp hd)) hp.le⟩
  · intro hc d K
    have hu := (zero_of_conjecture hc).const_mul (d:ℝ)
    rw [mul_zero] at hu
    obtain ⟨m,hK,hm,he⟩ := ((eventually_ge_atTop K).and
      ((eventually_gt_atTop 0).and (hu.eventually
        (gt_mem_nhds (by norm_num : (0:ℝ)<1))))).exists
    exact ⟨m,hK,hm,(hiff m d hm).mpr he⟩

end Collatz.Harmonic
