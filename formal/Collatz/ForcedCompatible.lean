import Collatz.ForcedThreeDef

/-!
# Adjacent odd charges and compatible inverse choices
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- An inverse target equal to two modulo three gains at least one
step. Its inverse under doubling must first spend a step doubling. -/
theorem save_one {n z : ℕ} (hn : 1 ≤ n) (hz : z%3=2) : Within n (worst n-1) z := by
  obtain ⟨y,_,hy,hm⟩ := large_unit (show z%3 ≠ 0 by omega) n 1 0
  have hh : 2*y ≡ z [MOD 3] :=
    hm.of_dvd (show 3 ∣ 3^(n+1) by exact dvd_pow_self _ (by omega))
  change 2*y%3=z%3 at hh
  apply table_transfer hm.symm
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,x,ha,ht,he,hx⟩ := covers_worst (n+1) y hy
    have hb : 1 < a := by
      by_contra! hu
      rw [show a = 1 by omega,pow_one] at he
      omega
    refine ⟨a-1,x,by omega,by omega,?_,?_⟩
    · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ha]
      exact he
    · rwa [show worst (n+1)-1-(a-1) = worst (n+1)-a by omega]

/-- If the first contribution reaches the budget and the budget
rose by two, leave a target congruent to two modulo three. -/
theorem compatible_gap {n t y : ℕ} (h : Within (n+1) t y) :
    ∃ e z : ℕ, 0 < e ∧ e ≤ t ∧ 2^e*y = 3*z+1 ∧
      Within n (t-e) z ∧ t-e+1 ≤ worst (n+1) ∧
      (t-e+1 = worst (n+1) → worst (n+1) = worst n + 2 → z%3=2) := by
  obtain ⟨e,z,he,ht,heq,hw,hp⟩ := short_tail h
  by_cases hs : t-e+1 = worst (n+1) ∧ worst (n+1) = worst n + 2 ∧ z%3 ≠ 2
  · have hn : 1 ≤ n := by
      by_contra! hn'
      have h₀ : worst 0 = 0 := Nat.eq_zero_of_le_zero (worst_le_four 0)
      have hx := hs.2.1
      rw [show n = 0 by omega, cost_one,h₀] at hx
      omega
    have hz := within_unit hw
    have hc := cost_lower hn
    have hu := save_one hn (show (4*z+1)%3=2 by omega)
    refine ⟨e+2,4*z+1,by omega,by omega,?_,hu.mono (by omega),by omega,by omega⟩
    rw [pow_add,mul_right_comm,heq]
    ring
  · exact ⟨e,z,he,ht,heq,hw,hp,by omega⟩

theorem adjacent_slack {e y z n t : ℕ} (he : 0 < e) (ht : e ≤ t) (heq : 2^e*y = 3*z+1)
    (hp : t-e+1 ≤ worst n) (hy : y%3=2) (hw : t = worst n + 1) :
    t-e+1 ≤ worst n - 1 := by
  by_contra! h
  rw [show e = 2 by omega] at heq
  norm_num at heq
  omega

/-- A path realizing the stronger bound when the target prevents
consecutive maximal contributions. Both bounds apply to one path. -/
theorem controlled_pair {j t y : ℕ} (h : Within j t y) :
    ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[t] x = y ∧ oddInputs t x = j ∧
      2 * Barrier.offset t x ≤ (pairEnvelope j).1 ∧
      (t = worst j + 1 → y%3=2 → 2 * Barrier.offset t x ≤ (pairEnvelope j).2) := by
  induction j generalizing t y with
  | zero =>
    have hu : y%3 ≠ 0 := h
    refine ⟨2^t*y,unit_double t hu,(doubles t y).1,(doubles t y).2,?_⟩
    rw [Barrier.offset,(doubles t y).1,(doubles t y).2,pow_zero,one_mul,Nat.sub_self]
    simp
  | succ j ih =>
    obtain ⟨e,z,he,ht,hz,hw,hp,hc⟩ := compatible_gap h
    obtain ⟨x,hx,h₁,h₂,h₃,h'⟩ := ih hw
    have hs : shortcut^[t] x = y := by
      rw [← Nat.add_sub_of_le ht, iterate_add_apply, h₁]
      exact (one_odd he hz).1
    have hj : oddInputs t x = j+1 := by
      rw [← Nat.sub_add_cancel ht, oddInputs_add_steps, h₁, h₂]
      exact congrArg (j+·) (one_odd he hz).2
    refine ⟨x,hx,hs,hj,?_⟩
    have h₄ := Barrier.offset_eq (t-e) x
    rw [h₁,h₂] at h₄
    have h₅ := Barrier.offset_eq t x
    have hpow : 2^t*y = 2^(t-e)*(3*z+1) := by
      rw [← hz,← mul_assoc,← pow_add,Nat.sub_add_cancel ht]
    rw [hs,hj,pow_succ,hpow] at h₅
    have h₆ : Barrier.offset t x = 3*Barrier.offset (t-e) x + 2^(t-e) := by
      linear_combination h₅ - 3*h₄
    have short (hle : t-e+1 ≤ worst (j+1)-1) :
        2 * Barrier.offset t x ≤ (pairEnvelope (j+1)).2 := by
      have hb := Nat.pow_le_pow_right (n := 2) (by decide) hle
      rw [pow_succ] at hb
      rw [pairEnvelope]
      dsimp only
      omega
    refine ⟨?_,fun h₇ hy => short (adjacent_slack he ht hz hp hy h₇)⟩
    rcases hp.eq_or_lt with heq|hsmall
    · have hh : 2 * Barrier.offset (t-e) x ≤
          if worst (j+1) = worst j + 2 then (pairEnvelope j).2 else (pairEnvelope j).1 := by
        split
        · rename_i hh
          exact h' (by omega) (hc heq hh)
        · exact h₃
      rw [pairEnvelope]
      dsimp only
      apply le_trans _ (le_max_right _ _)
      have hb := congrArg (fun k : ℕ => (2:ℕ)^k) heq
      simp only [pow_succ] at hb
      omega
    · exact (short (by omega)).trans (pairEnvelope_snd_le _)

theorem three_of_small (j : ℕ) (h : (pairEnvelope j).1 < 16*2^worst j) :
    bitsNeeded j ≤ worst j + 3 := by
  apply (bits_iff_some_time j _).mpr
  refine ⟨worst j,Eventually.of_forall fun y hy => ?_⟩
  obtain ⟨x,hx,ht,hj,ha,_⟩ := controlled_pair (covers_worst j y hy)
  exact ⟨x,hx,ht,hj,by rw [pow_add]; omega⟩

end Collatz.Carry.Forced
