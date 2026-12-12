import Collatz.DropTwelve
import Collatz.DropTransfer
import Collatz.CutEquivalence

/-!
# A longer minimum period from blocks of odd inputs
-/

namespace Collatz.Drop

open Finset Function
open scoped Classical

/-- Both comparisons are exact integer power tests. -/
theorem slope_lower :
    (3*effective+1)^12941 < (2:ℕ)^20511 * effective^12941 := by
  decide +kernel

theorem slope_upper : (2:ℕ)^1054 < 3^665 := by
  decide +kernel

private theorem blocks {t n s : ℕ} (hq : oddInputs t n = 12*s)
    (ha : ∀ i < t, floorValue ≤ shortcut^[i] n) :
    2^t * effective^(12*s) * shortcut^[t] n ≤ (3*effective+1)^(12*s) * n := by
  induction s generalizing t n with
  | zero =>
    have h := Phase.odd_upper _ _ _ ha
    rw [hq] at h
    simpa using h
  | succ s ih =>
    obtain ⟨i,hi,he⟩ := Cut.intermediate n t 12 (by omega)
    have h₁ := twelve he (fun j hj => ha j (hj.trans_le hi))
    have hd : oddInputs (t-i) (shortcut^[i] n) = 12*s := by
      have h := oddInputs_add_steps i (t-i) n
      rw [Nat.add_sub_of_le hi] at h
      omega
    have h₂ := ih hd (fun j hj => by
      rw [← iterate_add_apply]
      exact ha _ (by omega))
    rw [← iterate_add_apply, Nat.sub_add_cancel hi] at h₂
    rw [Nat.mul_succ, pow_add, pow_add]
    calc
      _ = 2^i*effective^12*(2^(t-i)*effective^(12*s)*shortcut^[t] n) := by
        conv => lhs; arg 1; arg 1; rw [← Nat.add_sub_of_le hi,pow_add]
        ring
      _ ≤ 2^i*effective^12*((3*effective+1)^(12*s)*shortcut^[i] n) :=
        Nat.mul_le_mul_left _ h₂
      _ = (3*effective+1)^(12*s)*(2^i*effective^12*shortcut^[i] n) := by ring
      _ ≤ (3*effective+1)^(12*s)*((3*effective+1)^12*n) :=
        Nat.mul_le_mul_left _ h₁
      _ = _ := by ring

private theorem laps {n d : ℕ} (he : shortcut^[d] n = n) (t : ℕ) :
    shortcut^[t*d] n = n ∧ oddInputs (t*d) n = t*oddInputs d n := by
  induction t with
  | zero => simp [oddInputs]
  | succ t ih =>
    rw [Nat.succ_mul,iterate_add_apply,he,ih.1,oddInputs_add_steps,ih.1,ih.2,Nat.succ_mul]
    exact ⟨rfl,rfl⟩

theorem cycle_bound {n d : ℕ} (hn : 0 < n) (he : shortcut^[d] n = n)
    (ha : ∀ i, floorValue ≤ shortcut^[i] n) :
    2^d * effective^oddInputs d n ≤ (3*effective+1)^oddInputs d n := by
  obtain ⟨hh,hq⟩ := laps he 12
  have h := blocks hq (fun i _ => ha i)
  rw [hh] at h
  have hl := Nat.le_of_mul_le_mul_right h hn
  apply le_of_not_gt
  intro ht
  have hw := Nat.pow_lt_pow_left ht (by decide : 12 ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm d 12,mul_comm (oddInputs d n) 12] at hw
  exact hw.not_ge hl

/-- Lower bounds for nonprincipal shortcut and ordinary periods, the
odd count, and simultaneous two-clock denominator. -/
theorem second_period {n : ℕ} (hn : 2 < n) (hp : n ∈ periodicPts shortcut) :
    let d := minimalPeriod shortcut n
    let e := minimalPeriod collatz n
    33452*d < 20511*e ∧ 1054*e < 1719*d ∧
    21565 ≤ d ∧ 35171 ≤ e ∧ 13606 ≤ oddInputs d n := by
  have hn' : 0 < n := by omega
  have hf := Phase.other_disjoint hn (Phase.Cycle.minimal hp) n ⟨0,rfl⟩
  have ha (i : ℕ) : floorValue ≤ shortcut^[i] n := by
    unfold floorValue
    by_contra! h
    exact hf ((reaches_shortcut_iterate i n).mp
      (reaches_checked (Bias.iter_pos hn' i) (by omega)))
  have he : shortcut^[minimalPeriod shortcut n] n = n :=
    isPeriodicPt_minimalPeriod shortcut n
  obtain ⟨hl,hu⟩ := Phase.fraction_of_upper hn' (minimalPeriod_pos_of_mem_periodicPts hp)
    he (cycle_bound hn' he ha) slope_lower slope_upper
  dsimp only
  rw [Phase.period_eq hn' hp]
  omega

end Collatz.Drop
