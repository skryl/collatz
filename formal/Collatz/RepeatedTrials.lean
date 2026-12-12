import Collatz.Trial
import Collatz.TrialBudget
import Collatz.Pause

/-!
# A probability bound with a quadratic exponent
-/

namespace Collatz.Block

open Pair

/-- Each successful trial costs at most a factor 16 in probability.
The work bound counts trials, while the duration bound pays for bits. -/
theorem repeated_trials :
    ∃ P₀ : ℕ, ∀ P ≥ P₀, ∀ b : ℕ, 128 ≤ b → b ≤ P^2 →
      ∀ r n : ℕ, ∀ S : Family,
        work P b (gap S) S.card ≤ P^3 →
        work P b (gap S) S.card ≤ r*b →
        duration P b (gap S) S.card ≤ n →
        minMass S ≤ (P:ℝ)^12 →
        (1/16:ℝ)^r ≤ fair advance n fused S := by
  obtain ⟨P₀, hreset⟩ := fair_reset
  refine ⟨max 256 P₀, ?_⟩
  intro P hP₀ b hb hb'
  have hp : 256 ≤ P := by omega
  have hreset' := hreset P (show P₀ ≤ P by omega)
  intro r
  induction r with
  | zero =>
    intro n S _ hw _ _
    have hs : S.card ≤ 1 := by
      unfold work at hw
      have hpos : 0 < 4*(b+P) := by omega
      by_contra! hn
      have := Nat.mul_pos hpos (show 0 < S.card by omega)
      omega
    rw [pow_zero, fair_fused_eq_one n S hs]
  | succ r ih =>
    intro n S hx hw hn hm
    by_cases hsmall : S.card ≤ 1
    · rw [fair_fused_eq_one _ S hsmall]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hc : 2 ≤ S.card := by omega
    have hg : gap S ≤ P^3 := (Nat.le_add_right _ _).trans hx
    have hsize := work_size (show 0 < P by omega) hx
    rw [Nat.succ_mul] at hw
    let G := max b (gap S)
    let t := exitCost b G
    have hneed := (reset_budget hp hb hb' hg (show 0 < S.card by omega)
      (Nat.zero_le (max b (gap S)+b+P))).2
    have hfits : t+P ≤ n := by unfold t G; omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hfits
    rw [Nat.add_assoc] at ha
    let v := (1/16:ℝ)^r
    have hv : 0 ≤ v := by unfold v; positivity
    have hstop (U : Family) (hu : U.card ≤ S.card) (hl : U.card < S.card ∨ Tie U)
        (hgap : gap U ≤ G+b) (hoff : minMass U ≤ (P:ℝ)^20) :
        v/4 ≤ fair advance (P+a) fused U := by
      rw [fair_add]
      refine hreset' U _ hu hsize hoff hl v hv _ (fused_fair_nonneg _) ?_
      intro V hV hd hmass
      rw [← gap_cast, ← gap_cast, ← Nat.cast_add] at hd
      have hg' := (Nat.cast_le (α := ℝ)).mp hd
      obtain ⟨hwork, htime⟩ := reset_budget hp hb hb' hg hV
        (hg'.trans (Nat.add_le_add_right hgap P))
      apply ih a V (by omega) (by omega) _ hmass
      unfold t G at ha
      omega
    have hq : v/4 ≤ fair advance n fused S → (1/16:ℝ)^(r+1) ≤ fair advance n fused S := by
      rw [pow_succ]
      unfold v at hv ⊢
      intro h
      linarith
    by_cases hti : Tie S
    · apply hq
      have hp1 : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
      apply le_trans (hstop S le_rfl (Or.inr hti) (by unfold G; omega)
        (hm.trans (pow_le_pow_right₀ hp1 (by decide))))
      exact fair_fused_mono (by omega) _
    rw [ha, show (1/16:ℝ)^(r+1) = v/4/4 by unfold v; rw [pow_succ]; ring]
    refine trial_lower hp hb (le_max_left ..) (trial_cap hp hb' hg) (by positivity)
      S hc hsize hti (le_max_right ..) (by omega) hm hstop ?_
    intro U hu ht hgap hmass
    have hpos := gap_pos (show 2 ≤ U.card by omega) ht
    obtain ⟨hwork, htime⟩ := descent_budget (P := P) (m := S.card) hgap hpos
    rw [← hu] at hwork htime
    have hbnd : duration P b (gap U) U.card ≤ P+a := by
      unfold t G at ha
      rw [hu] at htime ⊢
      omega
    have hU : v ≤ fair advance (P+a) fused U := by
      apply ih _ U _ _ hbnd hmass
      · rw [hu] at hwork ⊢
        omega
      rw [hu] at hwork ⊢
      omega
    linarith only [hv, hU]

end Collatz.Block
