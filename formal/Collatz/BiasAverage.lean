import Collatz.BiasDoubles

/-!
# Recovering a positive fraction of the missing density by short averages
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

variable {F : ℕ → ℕ → ℕ → ℝ}

noncomputable def average (f : ℕ → ℕ → ℕ → ℝ) (N t : ℕ) :=
  (∑ n ∈ Icc 1 N, f N t n / t) / N

private def Error (w : ℕ → ℝ) (N n : ℕ) : Prop := ¬ BlocksGood w N n ∨ Bad w 1 N n

private noncomputable def indicator (P : ℕ → Prop) (n : ℕ) : ℝ :=
  if P n then 1 else 0

private theorem total (P : ℕ → Prop) (N : ℕ) :
    (∑ n ∈ Icc 1 N, indicator P n) = count P N := by
  simp only [indicator,sum_boole,count,anchors]

private theorem indicator_range (P : ℕ → Prop) (n : ℕ) :
    indicator P n ∈ Set.Icc (0:ℝ) 1 := by
  unfold indicator
  split <;> simp

private theorem pointwise (hf : Observable F) {w : ℕ → ℝ} {N t : ℕ} (hw : 1 ≤ w N)
    (ht : 2*w N ≤ (t:ℝ)) (n : ℕ) :
    let e := 11 * w N / t + 2 * indicator (Error w N) n
    indicator Fails n / 4 - e ≤ F N t n / t ∧
    F N t n / t ≤ indicator Fails n + e := by
  have hp : 0 < (t:ℝ) := by linarith only [hw,ht]
  have hm : 0 ≤ 11 * w N / t := div_nonneg (by linarith only [hw]) hp.le
  have hb : |F N t n / t| ≤ 1 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr (hf.bound _ _ _)
  dsimp only
  have hi := indicator_range Fails n
  by_cases he : Error w N n
  · rw [show indicator (Error w N) n = 1 from ite_eq_left he]
    constructor <;> linarith only [hm,hi.1,hi.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hh := hf.good w N n hw (not_not.mp (not_or.mp he).1) (not_or.mp he).2 t ht
  rw [show indicator (Error w N) n = 0 from ite_eq_right he,mul_zero,add_zero]
  by_cases h : Fails n
  · rw [show indicator Fails n = 1 from ite_eq_left h]
    constructor
    · apply (le_div_iff₀ hp).mpr
      rw [sub_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [hh.2 h]
    · linarith only [hm,(abs_le.mp hb).2]
  rw [show indicator Fails n = 0 from ite_eq_right h,zero_div,zero_sub,zero_add,← neg_div,
    div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hp]
  exact abs_le.mp (hh.1 (not_not.mp h))

private theorem finite_avg (hf : Observable F) {w : ℕ → ℝ} {N t : ℕ} (hN : 0 < N)
    (hw : 1 ≤ w N) (ht : 2*w N ≤ (t:ℝ)) :
    let p := (count Fails N:ℝ)/N
    let e := 11 * w N / t + 2 * ((count (Error w N) N:ℝ) / N)
    p/4 - e ≤ average F N t ∧ average F N t ≤ p + e := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let e := fun n => 11*w N / t + 2*indicator (Error w N) n
  have he : (∑ n ∈ Icc 1 N, e n) =
      N * (11*w N/t) + 2 * (count (Error w N) N:ℝ) := by
    simp only [e,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,total]
    simp
  have h₁ := sum_le_sum (s := Icc 1 N) (fun n _ => (pointwise hf hw ht n).1)
  have h₂ := sum_le_sum (s := Icc 1 N) (fun n _ => (pointwise hf hw ht n).2)
  rw [sum_sub_distrib, ← Finset.sum_div,total,he] at h₁
  rw [sum_add_distrib,total,he] at h₂
  dsimp only [average]
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right h₁ hp.le)
    apply le_of_eq
    field_simp
  · apply le_trans (div_le_div_of_nonneg_right h₂ hp.le)
    apply le_of_eq
    field_simp

/-- Both normalized averages are squeezed between one quarter of
the missing density and all of it, with an error tending to zero
uniformly over **all** block lengths above the given scale. -/
theorem Observable.interval (hf : Observable F) {h : ℝ} (hd : HasDensity Reaches h)
    {m : ℕ → ℕ} (hm : Tendsto (fun N => (m N:ℝ) / Real.sqrt (bits N)) atTop atTop)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t ≥ m N, average F N t ∈
      Set.Icc ((1-h)/4-ε) (1-h+ε) := by
  let η := min (1/4:ℝ) (ε/44)
  have hpos : 0 < η := by unfold η; positivity
  let w := fun N => η * m N
  have hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop := by
    refine (tendsto_const_nhds.pos_mul_atTop hpos hm).congr fun N => ?_
    exact (mul_div_assoc _ _ _).symm
  have hE : Rare (Error w) := (block_law hw).union (bad_rare hw (by decide))
  have hp : Tendsto (fun N => (count Fails N:ℝ)/N) atTop (𝓝 (1-h)) := hd.compl
  unfold Rare at hE
  filter_upwards [eventually_gt_atTop 0,(slack_atTop hw).eventually (eventually_ge_atTop 1),
    hE.eventually (gt_mem_nhds (by positivity : 0 < ε/8)),
    hp.eventually (lt_mem_nhds (by linarith : 1-h-ε/4 < 1-h)),
    hp.eventually (gt_mem_nhds (by linarith : 1-h < 1-h+ε/4))]
    with N hN hw' hE' hL hU t ht
  have hm' : (m N:ℝ) ≤ t := Nat.cast_le.mpr ht
  have ha : w N ≤ (1/4) * (t:ℝ) := mul_le_mul (min_le_left _ _) hm'
    (by positivity) (by norm_num)
  have hb : w N ≤ ε/44 * (t:ℝ) := mul_le_mul (min_le_right _ _) hm'
    (by positivity) (by positivity)
  have ht' : 0 < (t:ℝ) := by linarith only [ha,hw']
  have hc : 11 * w N / t ≤ ε/4 := (div_le_iff₀ ht').mpr (by linarith only [hb])
  obtain ⟨hl,hu⟩ := finite_avg hf hN hw' (show 2 * w N ≤ (t:ℝ) by linarith only [ha,hw'])
  constructor <;> linarith only [hl,hu,hE',hL,hU,hc,he]

theorem Observable.sparse_iff (hf : Observable F) {m : ℕ → ℕ}
    (hm : Tendsto (fun N => (m N:ℝ) / Real.sqrt (bits N)) atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ t ≥ m N, average F N t < ε) ↔
    Conjecture := by
  obtain ⟨h,_,_,hc,hd,_⟩ := subcritical_coverage
  constructor
  · intro hv n hn
    by_contra h'
    have hp := hd.compl.pos (failure_positive_density hn h')
    have he : 0 < (1-h)/8 := by positivity
    obtain ⟨N,⟨t,ht,hs⟩,hu⟩ := ((hv _ he).and_eventually (hf.interval hd hm _ he)).exists
    linarith only [(hu t ht).1,hs]
  · intro h' ε he
    apply Eventually.frequently
    filter_upwards [hf.interval hd hm _ (half_pos he)] with N hN
    exact ⟨m N,le_rfl,by linarith only [(hN (m N) le_rfl).2,hc.mpr h',he]⟩

theorem Observable.zero_iff (hf : Observable F) {m : ℕ → ℕ}
    (hm : Tendsto (fun N => (m N:ℝ) / Real.sqrt (bits N)) atTop atTop) :
    Tendsto (fun N => average F N (m N)) atTop (𝓝 0) ↔ Conjecture := by
  constructor
  · intro ht
    refine (hf.sparse_iff hm).mp fun ε he => Eventually.frequently ?_
    filter_upwards [ht.eventually (gt_mem_nhds he)] with N hN
    exact ⟨m N,le_rfl,hN⟩
  intro hc
  obtain ⟨h,_,_,he,hd,_⟩ := subcritical_coverage
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hf.interval hd hm _ (half_pos hε)] with N hN
  rw [Real.dist_eq,sub_zero,abs_lt]
  obtain ⟨hl,hu⟩ := hN (m N) le_rfl
  constructor <;> linarith only [hε,hl,hu,he.mpr hc]

/-- Pointwise separation by the threshold 1/8, for all block lengths. -/
theorem Observable.separate (hf : Observable F) {m : ℕ → ℕ}
    (hm : Tendsto (fun N => (m N:ℝ) / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => ∃ t ≥ m N, ¬ ((t:ℝ) < 8 * F N t n ↔ Fails n)) := by
  let w := fun N => (m N:ℝ)/100
  have hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop := by
    refine (tendsto_const_nhds.pos_mul_atTop (by norm_num : (0:ℝ) < 1/100) hm).congr ?_
    intro N
    unfold w
    ring
  apply ((block_law hw).union (bad_rare hw (by decide : 0 < 1))).sub
  filter_upwards [(slack_atTop hw).eventually (eventually_ge_atTop 1)] with N hN n _ _ hn
  obtain ⟨t,ht,he⟩ := hn
  have hp : 100 * w N ≤ t := by
    unfold w
    linarith only [(Nat.cast_le.mpr ht : (m N:ℝ) ≤ t)]
  by_contra hb
  have hh := hf.good w N n hN (not_not.mp (not_or.mp hb).1) (not_or.mp hb).2 t
    (by linarith only [hp,hN])
  exact he ⟨fun h hf' => by linarith only [hp,hN,h,(abs_le.mp (hh.1 hf')).2],
    fun h => by linarith only [hp,hN,hh.2 h]⟩

end Collatz.Bias
