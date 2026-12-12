import Collatz.PhasePredBest
import Collatz.PhasePredScale
import Collatz.PhasePredLower

/-!
# Recovery of the transient probability from prediction

The optimum is over all lists chosen using the endpoint. Arithmetic
bounds give a single explicit list that covers every transient sample
outside a small initial interval. Thus sufficiently long fixed lists
approximate the transient fraction at all large sample sizes and
deadlines, and even one guess detects escape.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Clock
open scoped Classical

noncomputable def transientModel (N k : ℕ) := 1-totalMass*admitted N k

theorem transient_mem (N k : ℕ) : transientModel N k ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (show 0 ≤ totalMass from tsum_nonneg mass_nonneg)
    (admitted_mem N k).2).trans total_le_one),
    sub_le_self _ (mul_nonneg (tsum_nonneg mass_nonneg) (admitted_mem N k).1)⟩

theorem best_lower {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ p : ℕ,
      listCap p * transientModel N k - ε ≤ best (139+p) N k := by
  obtain ⟨K,hK⟩ := shell_success (half_pos he)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (transient_profile (half_pos he))
  refine ⟨K+L,?_⟩
  intro N hN k hk p
  obtain ⟨A,ha,hb⟩ := guess_lower N k p
  let P := fun y => y ∉ periodicPts shortcut
  have h := (hK N (by omega) k (by omega) P p A hb).trans (le_best N k ha)
  have hl : -(ε/2) ≤ selected k P N / N - transientModel N k :=
    (abs_lt.mp (hL N (by omega) k)).1.le
  linarith only [h,mul_le_mul_of_nonneg_left hl (listCap_mem p).1,
    mul_le_of_le_one_left (half_pos he).le (listCap_mem p).2]

theorem best_one_bounds {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K,
      transientModel N k / 145 - ε ≤ best 1 N k ∧
      best 1 N k ≤ (2/3)*transientModel N k + ε := by
  obtain ⟨K,hK⟩ := best_lower he
  obtain ⟨L,hL⟩ := best_upper 1 he
  refine ⟨K+L,?_⟩
  intro N hN k hk
  have ha := hK N (by omega) k (by omega) 5
  have hb := hL N (by omega) k (by omega)
  have hc := best_linear 144 N k
  norm_num [listCap] at ha hb hc
  exact ⟨by linarith only [ha,hc,(transient_mem N k).1,he],hb.le⟩

theorem best_approx {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K,
      |best m N k - transientModel N k| < ε := by
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)).eventually_lt_const (half_pos he)).exists
  refine ⟨139+p,?_⟩
  intro m hm
  obtain ⟨K,hK⟩ := best_lower (half_pos he)
  obtain ⟨L,hL⟩ := best_upper m he
  refine ⟨K+L,?_⟩
  intro N hN k hk
  have h₁ := (hK N (by omega) k (by omega) p).trans (best_mono hm N k)
  have h₂ : best m N k < listCap m * transientModel N k + ε :=
    hL N (by omega) k (by omega)
  rw [listCap,sub_mul,one_mul] at h₁
  rw [abs_lt]
  have ha := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (1/3)^p)
    (transient_mem N k).2
  have hb := mul_le_of_le_one_left (transient_mem N k).1 (listCap_mem m).2
  constructor <;> linarith only [ha,hb,h₁,h₂,hp]

theorem transient_late {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    Tendsto (fun N => transientModel N (k N)) atTop (𝓝 (1-totalMass)) := by
  have ht : Tendsto (fun N => admitted N (k N)) atTop (𝓝 1) :=
    (gaussian_curve (amplitude_pos (a:=1) (b:=0) (by norm_num)
      (by norm_num) (by norm_num)).ne').top.comp hk
  simpa only [mul_one,transientModel] using (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_mul totalMass)

theorem prediction_iff_model {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun N => best 1 N (k N)) atTop (𝓝 0) ↔
    Tendsto (fun N => transientModel N (k N)) atTop (𝓝 0) := by
  constructor
  · intro hh
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < ε / 300 := by positivity
    obtain ⟨K,hK⟩ := best_one_bounds he
    filter_upwards [eventually_ge_atTop K,hk.eventually (eventually_ge_atTop K),
      hh.eventually_lt_const he] with N hN hx hy
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (transient_mem _ _).1]
    linarith only [hε,hy,(hK N hN _ hx).1]
  intro hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := best_one_bounds (half_pos hε)
  filter_upwards [eventually_ge_atTop K,hk.eventually (eventually_ge_atTop K),
    hh.eventually_lt_const (half_pos hε)] with N hN hx hy
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (best_nonneg _ _ _)]
  linarith only [hε,hy,(hK N hN _ hx).2]

theorem prediction_iff :
    Tendsto (fun N => best 1 N (5*bits N)) atTop (𝓝 0) ↔
    ∀ n : ℕ, 0 < n → Ends n := by
  have ht : Tendsto (fun N => 5*bits N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left _ (by decide)) bits_atTop
  rw [prediction_iff_model ht,← no_escape_iff,eq_comm,← sub_eq_zero]
  have hh := transient_late linear_late
  exact ⟨fun h => tendsto_nhds_unique hh h,fun h => h ▸ hh⟩

end Collatz.Phase
