import Collatz.AdditiveFourier
import Collatz.AdditiveClock

/-!
# Uniform Fourier cancellation around the Gaussian transition
-/

namespace Collatz.Additive

open Mean Passage Clock Filter Topology Finset
open scoped Classical

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}
  {E : ℕ → ℕ → Prop}

/-- Simultaneous in the deadline and the frequency, with the deterministic
Gaussian center. -/
theorem clock_fourier (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ n ∈ range N,
        ((hit E k n - h * gaussian a b (displacement a b N k) : ℝ):ℂ) * z^n‖ ≤ ε*N := by
  obtain ⟨K,hK⟩ := (regular_clock ht hh hp hr).fourier (ε/2) (by positivity)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hit_uniform ht hh hp hr 0 (half_pos he))
  refine ⟨max K L, fun N hn k z hz => ?_⟩
  obtain ⟨hk,hl⟩ := max_le_iff.mp hn
  let c := avg N (hit E k)
  let μ := h * gaussian a b (displacement a b N k)
  have hc : ‖∑ n ∈ range N, ((c-μ:ℝ):ℂ) * z^n‖ ≤ ε/2*N := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sum_const, card_range, nsmul_eq_mul, mul_comm (ε/2)]
    exact mul_le_mul_of_nonneg_left (hL N hl k).le (Nat.cast_nonneg N)
  have hx (n : ℕ) : ((hit E k n-μ:ℝ):ℂ) = ((hit E k n-c:ℝ):ℂ) + ((c-μ:ℝ):ℂ) := by
    rw [← Complex.ofReal_add,sub_add_sub_cancel]
  change ‖∑ n ∈ range N, ((hit E k n-μ:ℝ):ℂ)*z^n‖ ≤ _
  simp_rw [hx,add_mul,sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add (hK N hk k z hz) hc).trans_eq (by ring))

end Collatz.Additive
