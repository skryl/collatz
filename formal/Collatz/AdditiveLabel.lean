import Collatz.AdditiveNear

/-!
# Fixed threshold labels satisfy uniform approximate invariance
-/

namespace Collatz.Additive

open Passage Finset Mean

/-- A bounded discrepancy dominated above B by a nonnegative cost
loses at most B in its initial entries. -/
theorem sum_except (B N : ℕ) (d e : ℕ → ℝ) (hd : ∀ n, d n ≤ 1)
    (he : ∀ n, 0 ≤ e n) (h : ∀ n ≥ B, d n ≤ e n) :
    (∑ n ∈ range N, d n) ≤ B + ∑ n ∈ range N, e n := by
  have h₁ (n : ℕ) (_ : n ∈ range N) :
      d n ≤ (if n < B then 1 else 0) + e n := by
    split
    · exact (hd n).trans (le_add_of_nonneg_right (he n))
    · rw [zero_add]
      exact h _ (by omega)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr ((card_le_card (show (range N).filter (· < B) ⊆ range B by
    intro n hn; exact mem_range.mpr (mem_filter.mp hn).2)).trans_eq (card_range B))

theorem shift_bound {B : ℕ} {f : ℕ → ℝ} (hf : Label B f) (N r t : ℕ) :
    (∑ n ∈ range N, |f (n+r) - f n|) ≤ (B+1 : ℝ) * 2^t +
      N * (1 - (count (BalancedMerger t (r+1)) (2^t) : ℝ) / 2^t) := by
  apply sum_merger_error B t (r+1) N (fun n => |f (n+r) - f n|)
  · intro n
    obtain ⟨a,b⟩ := hf.bound n
    obtain ⟨c,d⟩ := hf.bound (n+r)
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro n hn hw
    rw [← hf.iterate t (n+r) (by omega), (hw r (by omega)).2, hf.iterate t n hn,
        sub_self, abs_zero]

theorem near_label (B : ℕ) :
    Near (fun f : {f // Label B f} => f.val) shortcut id := by
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt ((B:ℝ)/ε)
  refine ⟨K, fun N hN f => ?_⟩
  let g := fun n => |f.val (shortcut n) - f.val n|
  have hg (n : ℕ) : g n ≤ 1 := by
    obtain ⟨a,b⟩ := f.property.bound (shortcut n)
    obtain ⟨c,d⟩ := f.property.bound n
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs (n : ℕ) (hn : B ≤ n) : g n ≤ 0 := by
    unfold g
    rw [f.property.step _ hn, sub_self, abs_zero]
  refine (sum_except B N g (fun _ => 0) hg (fun _ => le_rfl) hs).trans ?_
  rw [sum_const_zero, add_zero, mul_comm]
  exact ((div_lt_iff₀ he).mp (hK.trans_le (Nat.cast_le.mpr hN))).le

theorem shifts (B r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
      (∑ n ∈ range N, |f (n+r) - f n|) ≤ ε*N := by
  obtain ⟨N₀,h₀⟩ := (near_label B).shifts (fun f => f.property.bound) r ε he
  exact ⟨N₀, fun N hN f hf => h₀ N hN ⟨f,hf⟩⟩

/-- Multipliers supported on the primes two and three, with any fixed
nonnegative translation, preserve labels in mean absolute error. -/
theorem dilate (B a b r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
      (∑ n ∈ range N, |f ((2^a*3^b)*n+r) - f n|) ≤ ε*N := by
  obtain ⟨N₀,h₀⟩ := (near_label B).dilate (fun f => f.property.bound) a b r ε he
  exact ⟨N₀, fun N hN f hf => h₀ N hN ⟨f,hf⟩⟩

end Collatz.Additive
