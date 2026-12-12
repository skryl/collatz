import Collatz.AdditiveDeadline
import Collatz.ClockDeadline

/-!
# A finite additive test using two early starts and one late start
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

open Clock Deadline

/-- Complement an event on positive inputs only. The missing term at
zero contributes at most one in the unnormalized Fourier estimate. -/
theorem Approx.positive_complement {I : Type} {f : I → ℕ → ℝ} {u : ℕ → I → ℝ}
    (h : Approx f u) (hz : ∀ i, f i 0 = 0) :
    Approx (fun i n => if 0 < n then 1-f i n else 0) (fun N i => 1-u N i) := by
  have hu {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 1-x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  refine ⟨?_,fun N i => hu (h.center N i),?_⟩
  · intro i n
    split
    · exact hu (h.vals i n)
    · exact ⟨le_rfl,zero_le_one⟩
  intro δ hd
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  filter_upwards [h.bound (δ/2) (by positivity),eventually_ge_atTop L] with N hN hn
  intro i z hunit
  have he (n : ℕ) :
      ((↑(if 0 < n then 1-f i n else 0 : ℝ) : ℂ) - ↑(1-u N i : ℝ)) * z^n =
      -(((f i n:ℂ) - ↑(u N i)) * z^n) - if n=0 then 1 else 0 := by
    cases n with
    | zero => simp [hz]
    | succ n => simp; ring
  simp_rw [he, sum_sub_distrib, sum_neg_distrib]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  have h₁ : ‖∑ n ∈ range N, if n=0 then (1:ℂ) else 0‖ ≤ 1 := by
    rw [sum_ite_eq']
    split <;> simp
  apply (add_le_add (hN i z hunit) h₁).trans
  linarith only [(div_lt_iff₀ hd).mp (hL.trans_le (Nat.cast_le.mpr hn))]

private theorem positive_by (k n : ℕ) : hit (fun j => By j 1) k n = flag (By k 1) n := by
  cases n with
  | zero =>
    have hb : ¬ By k 1 0 := fun h => ordinary.zero ((ordinary.event k 0).mp h).1
    simp [hit,flag,hb]
  | succ n => simp [hit,flag]

/-- The first two coordinates reach one by a deadline in the Gaussian
transition. The third misses a later deadline. -/
noncomputable def mixed (u v : ℕ → ℕ) (N : ℕ) : ℝ :=
  let P := By (u (N+1)) 1
  proportion N P P (fun k => ¬ By (v (N+1)) 1 k)

theorem mixed_limit {h t : ℝ} (hd : HasDensity Reaches h)
    {u v : ℕ → ℕ} (hu : Tendsto (cutoff 1 1 u) atTop (𝓝 t))
    (hv : Tendsto (cutoff 1 1 v) atTop atTop) :
    Tendsto (mixed u v) atTop (𝓝 ((h * gaussian 1 1 t)^2 * (1-h))) := by
  have hh : h ∈ Set.Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto ((density_iff _ _).mp hd)
    (Eventually.of_forall fun N => avg_bound N _ (flag_bound Reaches))
  have ht := gaussian_curve ordinary.nontrivial
  let m := fun (k : ℕ → ℕ) (N : ℕ) => h * gaussian 1 1 (cutoff 1 1 k (N+1))
  have hm : Tendsto (m u) atTop (𝓝 (h * gaussian 1 1 t)) :=
    tendsto_const_nhds.mul ((ht.cont.tendsto t).comp (hu.comp (tendsto_add_atTop_nat 1)))
  have hv' : Tendsto (m v) atTop (𝓝 h) := by
    have hs : Tendsto (m v) atTop (𝓝 (h*1)) :=
      tendsto_const_nhds.mul (ht.top.comp (hv.comp (tendsto_add_atTop_nat 1)))
    rwa [mul_one] at hs
  rw [pow_two]
  refine ways_limit (P := fun N => By (u (N+1)) 1) (Q := fun N => By (u (N+1)) 1)
    (R := fun N k => ¬ By (v (N+1)) 1 k) ?_ hm hm (tendsto_const_nhds.sub hv')
  intro ε he
  have ha := clock_approx ordinary hh hd positive_rates.1
  have hb := ha.positive_complement (fun k => by rw [positive_by]; simp [flag])
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ha.products ha hb ε he)
  filter_upwards [eventually_ge_atTop K] with N hn
  have hn' (k n : ℕ) : (if 0 < n then 1-flag (By k 1) n else 0) =
      flag (fun n => ¬ By k 1 n) n := by
    by_cases hp : 0 < n <;> by_cases hq : By k 1 n <;> simp [flag,hp,hq]
  have hw := hK (N+1) (by omega) (u (N+1)) (u (N+1)) (v (N+1))
  simp_rw [positive_by, hn'] at hw
  exact hw

/-- One explicit fully finite comparison at each sum. -/
noncomputable def test (N : ℕ) : ℝ := mixed (rounded 1 1 0) (hundredths 723) N

theorem test_limit {h : ℝ} (hd : HasDensity Reaches h) :
    Tendsto test atTop (𝓝 ((h/2)^2*(1-h))) := by
  have ht := mixed_limit hd (rounded_cutoff positive_rates.1 0)
    (threshold_atTop _ (by exact_mod_cast rate_upper.1 : rate 1 1 < (723:ℕ)/(100:ℝ))
      (ratio_hundredths 723))
  rw [gaussian_half ordinary.nontrivial,← div_eq_mul_one_div] at ht
  exact ht

theorem test_iff :
    (∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ N ≥ L, test N ≤ ε) ↔ Conjecture := by
  obtain ⟨h,hp,_,he,hd,_⟩ := subcritical_coverage
  have ht := test_limit hd
  constructor
  · intro hs
    by_contra hc
    have hl : 0 < 1-h := hd.compl.pos (by
      unfold Conjecture at hc
      push Not at hc
      obtain ⟨n,hn,hf⟩ := hc
      exact failure_positive_density hn (fun ⟨k,hk⟩ => hf k hk))
    have hu : 0 < (h/2)^2*(1-h) := by positivity
    obtain ⟨L,hL⟩ := eventually_atTop.1
      (ht.eventually (lt_mem_nhds (half_lt_self hu)))
    obtain ⟨N,hn,hN⟩ := hs _ (half_pos hu) L
    exact not_lt.mpr hN (hL N hn)
  · intro hc ε hε L
    rw [he.mpr hc,sub_self,mul_zero] at ht
    exact ((eventually_ge_atTop L).and (ht.eventually_le_const hε)).exists

end Collatz.Additive
