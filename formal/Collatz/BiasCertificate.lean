import Collatz.BiasLimit
import Collatz.ClockDeadline

/-!
# An integer parity certificate and its limiting rejection rate
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- The finite parity test rejects when the odd count exceeds its bound. -/
def Reject (k t n : ℕ) : Prop := 5*t < 8*oddInputs t n + 5*k

theorem reject_iff (k t n : ℕ) :
    Reject k t n ↔ ((t:ℝ) - 5*k)/4 < excess t n := by
  have h : Reject k t n ↔ 5*(t:ℝ) < 8*(oddInputs t n:ℝ) + 5*k := by
    unfold Reject
    norm_cast
  rw [h, excess]
  constructor <;> intro h' <;> linarith only [h']

theorem visit_of_accept {k t n : ℕ} (hn : 0 < n) (hu : n < 2^k)
    (ha : ¬Reject k t n) :
    ∃ i ≤ t+70, shortcut^[i] n = 1 := by
  have hs : ¬ ∀ i < t, 32 ≤ shortcut^[i] n :=
    fun h => ha (many_of_avoid _ _ _ hn hu h)
  push Not at hs
  obtain ⟨i,hi,he⟩ := hs
  obtain ⟨j,hj,hr⟩ := small_visit _ (iter_pos hn i) he
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,hr]⟩

private theorem margin {H : ℕ → ℕ}
    (hh : Tendsto (fun N => ((H N:ℝ) - 5*bits N)/Real.sqrt (bits N)) atTop atTop) :
    Tendsto (fun N => min (((H N:ℝ) - 5*bits N)/16) ((bits N:ℝ)/200)
      / Real.sqrt (bits N)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hh.eventually (eventually_ge_atTop (16*b)),
    sqrt_bits_atTop.eventually (eventually_ge_atTop (200*b))] with N h₁ h₂
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N) : (0:ℝ) < bits N)
  apply (le_div_iff₀ hp).mpr
  apply le_min
  · linarith only [(le_div_iff₀ hp).mp h₁]
  · have hu := mul_le_mul_of_nonneg_right h₂ hp.le
    rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hu
    linarith only [hu]

/-- The test is one-sided for every start and asymptotically exact
for any horizon above 5k by more than the square root scale. -/
theorem certificate {H : ℕ → ℕ}
    (hh : Tendsto (fun N => ((H N:ℝ) - 5*bits N)/Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => ¬ (Reject (bits N) (H N) n ↔ Fails n)) := by
  simp only [reject_iff]
  apply separation (margin hh)
  filter_upwards with N
  have hp : 0 ≤ (bits N:ℝ) := Nat.cast_nonneg _
  have hu := mul_le_mul_of_nonneg_right rate_upper.2.1.le hp
  constructor
  · linarith only [min_le_left (((H N:ℝ) - 5*bits N)/16) ((bits N:ℝ)/200)]
  · linarith only [hu,hp,min_le_right (((H N:ℝ) - 5*bits N)/16) ((bits N:ℝ)/200)]

theorem certificate_limit {h : ℝ} (hd : HasDensity Reaches h) {H : ℕ → ℕ}
    (hh : Tendsto (fun N => ((H N:ℝ) - 5*bits N)/Real.sqrt (bits N)) atTop atTop) :
    Tendsto (fun N => (count (Reject (bits N) (H N)) N:ℝ)/N) atTop (𝓝 (1-h)) :=
  (certificate hh).agree hd.compl

theorem nine (k n : ℕ) : Reject k (9*k) n ↔ 5*k < oddInputs (9*k) n := by
  unfold Reject
  omega

/-- A test on the first 9k parities, with an explicit visit bound. -/
theorem short_certificate (k n : ℕ) (hn : 0 < n) (hu : n < 2^k)
    (hq : oddInputs (9*k) n ≤ 5*k) :
    ∃ i ≤ 9*k+70, shortcut^[i] n = 1 :=
  visit_of_accept hn hu (fun hr => hq.not_gt ((nine k n).mp hr))

theorem nine_limit {h : ℝ} (hd : HasDensity Reaches h) :
    Tendsto (fun N => (count (fun n => 5*bits N < oddInputs (9*bits N) n) N:ℝ)/N)
      atTop (𝓝 (1-h)) := by
  have hh := threshold_atTop (fun N => 9*bits N) (by norm_num : (5:ℝ) < 9)
    (tendsto_const_nhds.congr (by
      intro N
      have hp : 0 < (bits N:ℝ) := Nat.cast_pos.mpr (bits_pos N)
      push_cast
      rw [mul_div_cancel_right₀ _ hp.ne']))
  have he (k : ℕ) : Reject k (9*k) = (fun n => 5*k < oddInputs (9*k) n) :=
    funext fun n => propext (nine k n)
  simpa only [he] using certificate_limit hd hh

theorem small_iff {m c : ℕ → ℕ} {h : ℝ}
    (hm : Tendsto m atTop atTop) (ha : HasDensity Reaches h)
    (hc : Tendsto (fun N => (c N:ℝ)/m N) atTop (𝓝 (1-h))) :
    (∀ d K : ℕ, ∃ k ≥ K, d * c k < m k) ↔ Conjecture := by
  constructor
  · intro hs n hn
    by_contra h'
    have hp := ha.compl.pos (failure_positive_density hn h')
    obtain ⟨d,hd⟩ := exists_nat_gt (1/(1-h))
    have hd' : 0 < (d:ℝ) := lt_trans (by positivity) hd
    have ht := hc.eventually (lt_mem_nhds (show 1/(d:ℝ) < 1-h by
      rw [div_lt_iff₀ hd',mul_comm]
      exact (div_lt_iff₀ hp).mp hd))
    obtain ⟨K,hK⟩ := eventually_atTop.mp ht
    obtain ⟨k,hk,h₁⟩ := hs d K
    have h₂ : 0 < (m k:ℝ) := Nat.cast_pos.mpr (by omega)
    have h₃ := (div_lt_div_iff₀ hd' h₂).mp (hK k hk)
    rw [one_mul,mul_comm] at h₃
    exact h₁.not_ge (by exact_mod_cast h₃.le)
  · intro h' d K
    rw [ha.one_iff.mpr h',sub_self] at hc
    have hd := hc.const_mul (d:ℝ)
    rw [mul_zero] at hd
    obtain ⟨k,hk,hv,hs⟩ := ((eventually_ge_atTop K).and
      ((hm.eventually (eventually_ge_atTop 1)).and (hd.eventually
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))))).exists
    rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hv : 0 < (m k:ℝ)), one_mul] at hs
    exact ⟨k,hk,by exact_mod_cast hs⟩

/-- An integer-only sparse test for the full conjecture. -/
theorem nine_iff :
    (∀ d K : ℕ, ∃ X ≥ K,
      d * count (fun n => 5*bits X < oddInputs (9*bits X) n) X < X) ↔ Conjecture := by
  obtain ⟨h,_,_,_,hd,_⟩ := subcritical_coverage
  exact small_iff tendsto_id hd (nine_limit hd)

end Collatz.Bias
