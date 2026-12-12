import Collatz.QuadraticTransfer
import Collatz.QuadraticReal
import Collatz.QuadraticSchedule

/-!
# Quadratic coverage and the polynomial window criterion
-/

namespace Collatz

/-- For every prefix fraction 1/q, merging takes at most a quadratic
loss in the binary logarithm w of the width. -/
theorem dyadic_merger (q : ℕ) (hq : 0 < q) :
    ∃ Q R k₀ : ℕ, 0 < Q ∧ 0 < R ∧ ∀ k ≥ k₀, ∀ w : ℕ, Q*w ≤ k →
      ∀ D : ℕ, D ≤ 2^w →
      2^(k/q) ≤ 2^(R*(1+w^2/k)) * count (BalancedMerger (k/q) D) (2^(k/q)) := by
  obtain ⟨C,P₀,hC,hm⟩ := Block.quadratic_merger
  obtain ⟨Q,R,k₀,hQ,hR,hs⟩ := quadratic_schedule C P₀ q hC hq
  refine ⟨Q,R,k₀,hQ,hR,?_⟩
  intro k hk w hw D hD
  obtain ⟨P,b,hp,hb,hb',hd,hfit,hcost⟩ := hs k hk w hw
  exact (hm P hp b hb hb' D (k/q)
    (hD.trans (Nat.pow_le_pow_right (by decide) hd)) hfit).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcost))

/-- The constants Q and R are chosen before any density witness. -/
theorem dyadic_miss_lower : DyadicMissLower := by
  obtain ⟨q,hq,hp⟩ := absolute_prefix_transfer
  obtain ⟨Q,R,k₀,hQ,hR,hm⟩ := dyadic_merger q (by omega)
  refine ⟨Q,R,hQ,hR,?_⟩
  intro hf
  have hex : ∃ n, 0 < n ∧ Fails n := by
    by_contra! h
    exact hf (fun n hn => by
      by_contra hn'
      exact h n hn hn')
  obtain ⟨n,hn,hf'⟩ := hex
  obtain ⟨d,M,hd,hden⟩ := failure_positive_density hn hf'
  obtain ⟨X₀,htr⟩ := hp d M hd hden
  refine ⟨16*d,max X₀ (2^k₀), by positivity,?_⟩
  intro X hx w hw
  have hx₁ : 2^k₀ ≤ X := by omega
  have hx₂ : 0 < X := (Nat.two_pow_pos _).trans_le hx₁
  have hk := (Nat.le_log2 hx₂.ne').mpr hx₁
  exact transfer_many (prefixLength_bound q hx₂)
    (hm X.log2 hk w hw (2^w) le_rfl) (htr X (by omega))

theorem quadratic_coverage : QuadraticMissLower :=
  quadratic_miss_lower dyadic_miss_lower

/-- Power savings larger than Cp² suffice for small powers p. -/
theorem polynomial_criterion :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p q : ℝ,
      0 < p → p ≤ c → C*p^2 < q → (PowerWindowBound p q ↔ Conjecture) :=
  power_coverage_exponents_iff dyadic_miss_lower

/-- In particular, a power saving of p/100 suffices for any one
sufficiently small fixed p. -/
theorem polynomial_coverage_iff :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      (PowerWindowBound p (p/100) ↔ Conjecture) :=
  power_coverage_iff dyadic_miss_lower

end Collatz
