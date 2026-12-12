import Collatz.QuadraticCoverage
import Collatz.DecideBudget

/-!
# Entirely finite comparisons at moving and prescribed widths
-/

namespace Collatz

/-- Under universal convergence there is a single finite odd budget for
each finite sample. This implication gives no quantitative budget. -/
theorem finite_sample_budget (hc : Conjecture) (X : ℕ) :
    ∃ j, ∀ n : ℕ, 1 ≤ n → n ≤ X → Budget j n := by
  induction X with
  | zero => exact ⟨0, fun n h h' => by omega⟩
  | succ X ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := (reaches_iff_exists_budget _).mp (hc (X+1) (by omega))
    refine ⟨max j k, ?_⟩
    intro n hn h
    rcases h.eq_or_lt with rfl|hl
    · exact hk.mono (le_max_right ..)
    exact (hj n hn (by omega)).mono (le_max_left ..)

theorem finite_sample_zero (hc : Conjecture) (X D : ℕ) (hD : 1 ≤ D) :
    ∃ j, budgetMissCount j D X = 0 := by
  obtain ⟨j,hj⟩ := finite_sample_budget hc X
  refine ⟨j,?_⟩
  rw [budgetMissCount_eq_count, count, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hl,hu,h⟩ := mem_anchors.mp hn
  exact h 0 hD (hj n hl hu)

/-- Varying windows whose log widths grow faster than √log X. The
test permits a finite, sample-dependent number of odd inputs. -/
theorem moving_budget_iff :
    (∀ a : ℕ, 1 ≤ a → ∃ k w j : ℕ, a ≤ k ∧ a*w ≤ k ∧ a*k ≤ w^2 ∧
      2^(a*(w^2/k)) * budgetMissCount j (2^w) (2^k) < 2^k) ↔ Conjecture := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨Q,C,_,_,ht⟩ := dyadic_miss_lower
    obtain ⟨d,X₀,_,hd⟩ := ht hf
    let a := Q+X₀+d+2*C+1
    obtain ⟨k,w,j,hk,hw,ha,hsmall⟩ := h a (by unfold a; omega)
    have hx : X₀ ≤ 2^k := le_trans (by unfold a at hk; omega : X₀ ≤ k) Nat.lt_two_pow_self.le
    have hr : (2^k:ℕ).log2 = k :=
      (Nat.log2_eq_iff (Nat.two_pow_pos k).ne').mpr ⟨le_rfl,
        Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)⟩
    have hq : Q*w ≤ k := (Nat.mul_le_mul_right w (show Q ≤ a by unfold a; omega)).trans hw
    have hl := hd (2^k) hx w
    rw [hr] at hl
    have hwa : a ≤ w^2/k :=
      (Nat.le_div_iff_mul_le (show 0 < k by unfold a at hk; omega)).mpr ha
    have hwa' : 1 ≤ w^2/k := by unfold a at hwa; omega
    have hpen : d * 2^(C*(1+w^2/k)) ≤ 2^(a*(w^2/k)) := by
      apply (Nat.mul_le_mul_right _ (show d ≤ 2^d from Nat.lt_two_pow_self.le)).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h₁ := Nat.mul_le_mul_left (d+C) hwa'
      have h₂ := Nat.mul_le_mul_right (w^2/k) (show d+2*C ≤ a by unfold a; omega)
      linarith
    exact hsmall.not_ge ((hl hq).trans (Nat.mul_le_mul hpen (misses_le_budgetMissCount _ _ _)))
  · intro hc a ha
    obtain ⟨j,hj⟩ := finite_sample_zero hc (2^(a^3)) (2^(a^2)) (Nat.two_pow_pos _)
    exact ⟨a^3,a^2,j,Nat.le_self_pow (by decide) _, by ring_nf; omega, by ring_nf; omega,
      by rw [hj,mul_zero]; positivity⟩

/-- No selection of widths is needed. The sample has m³ bits of
logarithmic size and the window has m². -/
theorem cubic_budget_iff :
    (∀ a : ℕ, 1 ≤ a → ∃ m j : ℕ, a ≤ m ∧
      2^(a*m) * budgetMissCount j (2^(m^2)) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  constructor
  · intro h
    apply moving_budget_iff.mp
    intro a ha
    obtain ⟨m,j,hm,hgap⟩ := h a ha
    have hp : 0 < m := by omega
    have hq : (m^2)^2/m^3 = m := by
      rw [show (m^2)^2 = m^3*m by ring, Nat.mul_div_cancel_left _ (by positivity)]
    refine ⟨m^3,m^2,j,hm.trans (Nat.le_self_pow (by decide) _), ?_, ?_, ?_⟩
    · rw [show m^3 = m*m^2 by ring]
      exact Nat.mul_le_mul_right _ hm
    · rw [show (m^2)^2 = m*m^3 by ring]
      exact Nat.mul_le_mul_right _ hm
    · rwa [hq]
  · intro hc a _
    obtain ⟨j,hj⟩ := finite_sample_zero hc (2^(a^3)) (2^(a^2)) (Nat.two_pow_pos _)
    exact ⟨a,j,le_rfl,by rw [hj,mul_zero]; positivity⟩

/-- Same test in terms of the sorted hits with sentinels. -/
theorem cubic_gaps_iff :
    (∀ a : ℕ, 1 ≤ a → ∃ m j : ℕ, a ≤ m ∧
      2^(a*m) * gapSum (2^(m^2)) 0 (2^(m^3)+2^(m^2))
        (anchors (Budget j) (2^(m^3)+2^(m^2)-1)).sort < 2^(m^3)) ↔ Conjecture := by
  have h (m j : ℕ) := count_avoids_eq_gapSum (Budget j) (2^(m^3)) (2^(m^2)) (Nat.two_pow_pos _)
  simpa only [budgetMissCount_eq_count, h] using cubic_budget_iff

end Collatz
