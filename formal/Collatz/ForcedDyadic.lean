import Collatz.ForcedRemainder

/-!
# Growth under a dyadic recurrence

At a depth where four extra bits do not suffice, the additive term
in the recurrence is a power of two bounded by 3/31 of the previous
value. Keep the rounding. Doublings commute with this rounded map on
the range we use, so a single finite orbit bounds an arbitrary mixture
of rounded steps and steps with growth at most eight.
-/

namespace Collatz.Carry.Forced

open Function

/-- Round the additive part of the growth allowance down to a power
of two. The inputs in the recurrence are at least 32. -/
def dyadic (v : ℕ) : ℕ := 3*v + 2^((3*v/31).log2)

theorem dyadic_step {w v : ℕ} (h : 31*2^w ≤ 3*v) :
    3*v+2^w ≤ dyadic v := by
  have h₀ : 0 < 2^w := by positivity
  have h₁ : 2^w ≤ 3*v/31 := by omega
  exact Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (h₀.trans_le h₁).ne').mpr h₁)) _

theorem dyadic_mono : Monotone dyadic := by
  intro v w h
  unfold dyadic
  gcongr
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right (by omega)

theorem dyadic_twice (v : ℕ) (hv : 11 ≤ v) :
    dyadic (2*v) = 2*dyadic v := by
  have hv₀ : 3*v/31 ≠ 0 := by omega
  have h₁ := Nat.log2_self_le hv₀
  have h₂ := Nat.lt_log2_self (n := 3*v/31)
  have h : (3*(2*v)/31).log2 = (3*v/31).log2 + 1 := by
    rw [Nat.log2_eq_iff (by omega), pow_succ _ ((3*v/31).log2+1)]
    constructor
    · rw [pow_succ]; omega
    · omega
  unfold dyadic
  rw [h,pow_succ]
  omega

theorem dyadic_scale (k v : ℕ) (hv : 11 ≤ v) :
    dyadic (2^k*v) = 2^k*dyadic v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : v ≤ 2^k*v := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc,dyadic_twice _ (by omega),ih,mul_assoc]

private theorem iter_ge (n v : ℕ) : v ≤ dyadic^[n] v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_right _ _))

theorem dyadic_iter_scale (n k v : ℕ) (hv : 11 ≤ v) :
    dyadic^[n] (2^k*v) = 2^k*dyadic^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,dyadic_scale _ _ (hv.trans (iter_ge n v)),iterate_succ_apply']

set_option maxRecDepth 4096 in
private theorem cycle : dyadic^[55] 33 ≤ 2^89 * 33 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem table :
    ∀ i : Fin 55, (dyadic^[(i:ℕ)] 33)^55 ≤ 64^55 * 2^(89*(i:ℕ)) := by
  decide +kernel

/-- The rounded step has growth exponent at most 89/55. -/
theorem dyadic_iter (b : ℕ) :
    (dyadic^[b] 33)^55 ≤ 64^55 * 2^(89*b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b < 55
    · exact table ⟨b,hb⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hb)
    rw [iterate_add_apply]
    have h₁ := (dyadic_mono.iterate n) cycle
    rw [dyadic_iter_scale n 89 33 (by decide)] at h₁
    apply (Nat.pow_le_pow_left h₁ 55).trans
    rw [mul_pow,← pow_mul]
    apply (Nat.mul_le_mul_left _ (ih n (by omega))).trans
    rw [mul_left_comm,←pow_add,show 89*55+89*n = 89*(n+55) by omega]


/-- Price each exceptional step at exponent three and every other step
at the long-run dyadic rate. The one-bit initial reserve covers the
largest excess within the period. -/
theorem dyadic_count (V G : ℕ → ℕ) (hV : V 5 ≤ 32*2^14) (hG : G 5 = 5)
    (hs : ∀ n, 5 ≤ n →
      (V (n+1) ≤ 8*V n ∧ G (n+1) = G n+1) ∨
      (V (n+1) ≤ dyadic (V n) ∧ G (n+1) = G n))
    {N w : ℕ} (hN : 5 ≤ N) (hw : 32*2^w ≤ V N) :
    55*w ≤ 89*N + 76*G N := by
  have bound : ∀ n, 5 ≤ n → 5 ≤ G n ∧ G n ≤ n ∧
      V n ≤ 2^(3*G n - 1) * dyadic^[n-G n] 33 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hG]
      exact ⟨by omega, by omega, hV.trans (by decide +kernel)⟩
    | succ n hn ih =>
      obtain ⟨hg, hu, hv⟩ := ih
      rcases hs n hn with ⟨hs', he⟩ | ⟨hs', he⟩
      · refine ⟨by omega, by omega, ?_⟩
        apply hs'.trans
        apply (Nat.mul_le_mul_left 8 hv).trans
        rw [show n+1-G (n+1) = n-G n by omega,
          show 3*G (n+1)-1 = 3+(3*G n-1) by omega, pow_add, mul_assoc]
        exact le_rfl
      · refine ⟨by omega, by omega, ?_⟩
        apply hs'.trans
        apply (dyadic_mono hv).trans
        rw [he, show n+1-G n = n-G n+1 by omega, iterate_succ_apply',
          dyadic_scale _ _ ((show 11 ≤ 33 by decide).trans (iter_ge _ _))]
  obtain ⟨hg, hu, hv⟩ := bound N hN
  have h := Nat.pow_le_pow_left (hw.trans hv) 55
  rw [show 32 = (2:ℕ)^5 by decide, ← pow_add, ← pow_mul, mul_pow, ← pow_mul] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (dyadic_iter (N-G N)))
  rw [show 64 = (2:ℕ)^6 by decide, ← pow_mul, ← pow_add, ← pow_add,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h'
  omega

end Collatz.Carry.Forced
