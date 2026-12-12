import Collatz.TraceEntropy

/-!
# The critical entropy bound with arbitrary translates and odd counts
-/

namespace Collatz.Trace

open Finset Filter Topology
open scoped Classical

/-- After enlarging g to 2g+8 there is room for the entire geometric
sum over odd labels, with half the budget left for large labels. -/
private theorem joint_slack (k g : ℕ) (hg : g+8 ≤ k) :
    4 * (64 * (2:ℝ)^((1/2:ℝ)*((2*g+8:ℕ):ℝ))) *
        (2:ℝ)^(parityEntropy*((k-(g+8):ℕ):ℝ)) ≤
      32 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*g) := by
  have he : (1/2:ℝ)*((2*g+8:ℕ):ℝ) +
        parityEntropy*((k-(g+8):ℕ):ℝ) + 3 ≤
      parityEntropy*k + (1/2:ℝ)*g := by
    rw [Nat.cast_sub hg]
    push_cast
    linarith only [parityEntropy_lower, mul_le_mul_of_nonneg_right parityEntropy_lower
      (Nat.cast_nonneg (α := ℝ) g), Nat.cast_nonneg (α := ℝ) g]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he)
      (by norm_num : (0:ℝ) ≤ 32))
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_ofNat]
  exact le_of_eq (by ring)

private theorem joint_short (s k t g : ℕ) (hk : k < g+8) :
    ((jointImage t s k).card : ℝ) ≤
      64 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*g) := by
  have hh : (jointImage t s k).card ≤ 2^k :=
    card_image_le.trans (by simp)
  apply (Nat.cast_le (α := ℝ) |>.mpr hh).trans
  push_cast
  rw [← Real.rpow_natCast,show (64:ℝ) = 2^(6:ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have he : (k:ℝ) < g+8 := by exact_mod_cast hk
  linarith only [he, mul_le_mul_of_nonneg_right parityEntropy_lower
    (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) g]

private theorem joint_rounds (b s k t g : ℕ) (ht : b*k ≤ t)
    (hn : k+(g+8) ≤ 2^b*(g+8)) :
    ((jointImage t s k).card : ℝ) ≤
      64 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*g) := by
  induction b generalizing s k t g with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact joint_short s k t g (by omega)
  | succ b ih =>
    by_cases hk : k < g+8
    · exact joint_short s k t g hk
    have hg := le_of_not_gt hk
    rw [Nat.succ_mul] at ht
    obtain ⟨l,rfl⟩ : ∃ l, t=k+l := ⟨t-k, by omega⟩
    apply (joint_split_count l s k (k-(g+8))).trans
    rw [show (64:ℝ) = 32+32 by norm_num, add_mul 32]
    apply add_le_add
    · apply (entropy_heavy k (k-(g+8)) s (by omega) _
        (fun _ hm => mem_Ico.mp (mem_filter.mp hm).1)
        (fun _ hm => (mem_filter.mp hm).2.le)).trans
      rw [Nat.cast_sub hg, Nat.cast_add, Nat.cast_ofNat]
      rw [show parityEntropy*k + (1/2:ℝ)*(k-(k-(g+8:ℝ))) =
          parityEntropy*k + (1/2:ℝ)*g + 4 by ring, Real.rpow_add (by norm_num),
          Real.rpow_ofNat]
      exact le_of_eq (by ring)
    apply le_trans _ (joint_slack k g hg)
    apply light_bound (by positivity) (by linarith only [parityEntropy_lower])
    intro i hi u
    have ht' : b*i ≤ l :=
      (Nat.mul_le_mul_left b (show i ≤ k by omega)).trans (by omega)
    have hn' : i+(2*g+8+8) ≤ 2^b*(2*g+8+8) := by
      rw [show 2*g+8+8=2*(g+8) by omega, ← mul_assoc, ← pow_succ]
      omega
    apply (ih _ _ _ _ ht' hn').trans_eq
    rw [Real.rpow_add (by norm_num)]
    ring

/-- The bound 64 · 2^(H k) retains odd counts and is uniform in the
location. It needs only b blocks if k+8 ≤ 8 · 2^b. -/
theorem jointImage_entropy (s k t b : ℕ) (ht : b*k ≤ t) (hn : k+8 ≤ 8*2^b) :
    ((jointImage t s k).card : ℝ) ≤ 64 * (2:ℝ)^(parityEntropy*k) := by
  simpa using joint_rounds b s k t 0 ht (by omega)

theorem jointImage_limit (s k t : ℕ) (ht : imageTime k ≤ t) :
    ((jointImage t s k).card : ℝ) ≤ 64 * (2:ℝ)^(parityEntropy*k) := by
  have hp : k < 2^(k.log2+1) := by
    by_cases h : k = 0
    · subst k
      positivity
    exact (Nat.log2_lt h).mp (Nat.lt_succ_self k.log2)
  exact jointImage_entropy _ _ _ _ ht (by omega)

/-- Every simple shortcut segment has few visits in any translated
interval. The additive term allows for a trajectory ending there. -/
theorem simple_visits_limit (x L s k : ℕ)
    (hs : Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L}) :
    (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
      64 * (2:ℝ)^(parityEntropy*k) + imageTime k := by
  apply (Nat.cast_le (α := ℝ) |>.mpr (simple_visits x L (imageTime k) s k hs)).trans
  rw [Nat.cast_add]
  exact add_le_add (jointImage_limit _ _ _ le_rfl) le_rfl

/-- This includes arbitrary sets of points on disjoint trajectories. -/
theorem injective_translated (A : Finset ℕ) (s k : ℕ) (ha : A ⊆ Ico s (s+2^k))
    (hp : Set.InjOn (shortcut^[imageTime k]) (A : Set ℕ)) :
    (A.card : ℝ) ≤ 64 * (2:ℝ)^(parityEntropy*k) := by
  apply le_trans _ (jointImage_limit s k _ le_rfl)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n => (shortcut^[imageTime k] n, oddInputs (imageTime k) n))
  · exact fun x hx => mem_image.mpr ⟨x,ha hx,rfl⟩
  · exact fun x hx y hy he => hp hx hy (congrArg Prod.fst he)

/-- The constraint holds for any collection of periodic points,
including points on different cycles, even far from zero. -/
theorem periodic_translated (A : Finset ℕ) (s k : ℕ) (ha : A ⊆ Ico s (s+2^k))
    (hp : ∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) :
    (A.card : ℝ) ≤ 64 * (2:ℝ)^(parityEntropy*k) := by
  exact injective_translated A s k ha (periodic_inj A (imageTime k) hp)

/-- Every fixed positive number of rounds yields an exact exponential
tradeoff. Increasing the fixed number of rounds makes the excess above
the parity entropy arbitrarily small, still at linear time. -/
theorem jointImage_linear (s k t b : ℕ) (hb : 0 < b) (ht : b*k ≤ t) :
    ((jointImage t s k).card : ℝ) ≤
      64 * (2:ℝ)^((parityEntropy + 1/(2*((2:ℝ)^b-1)))*k) := by
  let r := 2^b-1
  let g := k/r
  have hp : 1 < 2^b := Nat.one_lt_pow hb.ne' (by decide)
  have hr : 0 < r := by unfold r; omega
  have hg : k < r*(g+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self g)
  have hn : k+(g+8) ≤ 2^b*(g+8) := by
    rw [show 2^b = r+1 by unfold r; omega, Nat.add_mul, one_mul]
    rw [Nat.mul_add, Nat.mul_one] at hg
    rw [Nat.mul_add]
    omega
  apply (joint_rounds b s k t g ht hn).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [add_mul, show (2:ℝ)^b-1=(r:ℝ) by unfold r; rw [Nat.cast_sub hp.le]; norm_num]
  apply add_le_add le_rfl
  have hmk : (g:ℝ)*r ≤ (k:ℝ) := by exact_mod_cast (Nat.div_mul_le_self k r)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [div_mul_eq_mul_div _ (2*(r:ℝ)), le_div_iff₀ (by positivity)]
  linarith only [hmk]

end Collatz.Trace
