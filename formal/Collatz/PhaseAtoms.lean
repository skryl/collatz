import Collatz.PhaseVisits

/-!
# Negligible moving clock boundaries

A clock uniformly distributed in every fixed modulus has asymptotically
negligible mass on any fixed-width moving interval. The same estimate
holds after arbitrary thinning of the visiting set.
-/

namespace Collatz.Phase

open Passage Mean Finset Filter
open scoped Classical

private theorem Uniform.small_residues {P : ℕ → Prop} {c : ℕ → ℕ} {h : ℝ}
    (hu : Uniform P c h) (ε : ℝ) (he : 0 < ε) :
    ∃ d N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ℕ,
      avg N (flag (fun n => P n ∧ c n ≡ j [MOD d])) ≤ ε := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max (h / ε) 0)
  have hd₀ : (0 : ℝ) < d := (le_max_right _ _).trans_lt hd
  have hd' : 0 < d := by exact_mod_cast hd₀
  have hδ : h / d < ε := (div_lt_iff₀ hd₀).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ he).1 ((le_max_left _ _).trans_lt hd))
  have hh : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range d,
      avg N (flag (fun n => P n ∧ c n ≡ i [MOD d])) < ε := by
    apply (eventually_all_finset _).2
    intro i _
    exact ((moving_density (fun _ n => P n ∧ c n ≡ i [MOD d]) _).1
      (hu hd' (fun _ => i))).eventually_lt_const hδ
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hh
  refine ⟨d,N₀,?_⟩
  intro N hN j
  simpa only [Nat.ModEq, Nat.mod_mod] using
    (h₀ N hN (j%d) (mem_range.mpr (Nat.mod_lt _ hd'))).le

theorem Uniform.boundary {P : ℕ → Prop} {c : ℕ → ℕ} {h : ℝ}
    (hu : Uniform P c h) (t : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L z : ℕ, ∀ Q : ℕ → Prop, (∀ n, Q n → P n) →
      |avg N (flag (fun n => Q n ∧ c n + z + t ≤ L)) -
       avg N (flag (fun n => Q n ∧ c n + z ≤ L))| ≤ ε := by
  induction t generalizing ε with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp [he.le]⟩
  | succ t ih =>
    obtain ⟨N₀,h₀⟩ := ih (ε/2) (half_pos he)
    obtain ⟨d,N₁,h₁⟩ := hu.small_residues (ε/2) (half_pos he)
    refine ⟨N₀+N₁,?_⟩
    intro N hN L z Q hQ
    apply (abs_sub_le _ _ _).trans
    refine (add_le_add ?_ (h₀ N (by omega) L z Q hQ)).trans_eq (add_halves ε)
    apply le_trans _ (h₁ N (by omega) (L-z-t))
    unfold avg
    rw [← sub_div, abs_div, abs_of_nonneg (show (0:ℝ) ≤ (N:ℝ) by positivity), ← sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n _
    by_cases hn : 0 < n ∧ Q n
    · by_cases hl : c n + z + t = L
      · have hh : c n + z + (t+1) > L := by omega
        have hc : c n ≡ L-z-t [MOD d] := by
          rw [show L-z-t = c n by omega]
        simp [flag, hn.1, hn.2, hQ n hn.2, hc, hl.le, hh.not_ge]
      · have heq : c n + z + (t+1) ≤ L ↔ c n + z + t ≤ L := by omega
        have H : flag (fun n => Q n ∧ c n + z + (t+1) ≤ L) n =
            flag (fun n => Q n ∧ c n + z + t ≤ L) n := by simp [flag, heq]
        rw [H, sub_self, abs_zero]
        exact
          (flag_bound (fun n => P n ∧ c n ≡ L-z-t [MOD d]) n).1
    · have hz (b : Prop) : ¬(0 < n ∧ Q n ∧ b) := fun a => hn ⟨a.1, a.2.1⟩
      simpa only [flag, hz, ite_false, sub_self, abs_zero] using
        (flag_bound (fun n => P n ∧ c n ≡ L-z-t [MOD d]) n).1

end Collatz.Phase
