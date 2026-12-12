import Collatz.Frontier
import Collatz.BlockPositive
import Collatz.LocalExit

/-!
# Controlling offsets through an interrupted descent
-/

namespace Collatz.Block

theorem gap_le_advance (S : Family) (b : Bool) : gap S ≤ gap (advance S b) + 1 := by
  by_cases hs : S.Nonempty
  · have hu : (advance S b).Nonempty := hs.image _
    have hmax : S.sup' hs Prod.fst ≤ (advance S b).sup' hu Prod.fst := by
      apply Finset.sup'_le
      intro u h
      exact le_trans (show u.1 ≤ (next u b).1 by simp only [next]; omega)
        (Finset.le_sup' Prod.fst (mem_advance.mpr ⟨u, h, rfl⟩))
    have hmin : (advance S b).inf' hu Prod.fst ≤ S.inf' hs Prod.fst + 1 := by
      obtain ⟨u, h, he⟩ := Finset.exists_mem_eq_inf' hs Prod.fst
      rw [he]
      exact (Finset.inf'_le Prod.fst (mem_advance.mpr ⟨u, h, rfl⟩)).trans
        (show (next u b).1 ≤ u.1 + 1 by simp only [next]; omega)
    rw [gap, dite_eq_left hs, gap, dite_eq_left hu]
    omega
  · rw [gap, dite_eq_right hs]
    exact Nat.zero_le _

/-- Offset cost before allowing j more mixing steps. The cost for a
smaller j is higher, paying for a possible earlier lower exit. -/
noncomputable def reserve (m t j : ℕ) (S : Family) : ℝ :=
  (31/32 : ℝ)^j * minMass S + (t:ℝ) * ((m:ℝ) + 1)

theorem reserve_nonneg (m t j : ℕ) (S : Family) : 0 ≤ reserve m t j S := by
  have := minMass_nonneg S
  unfold reserve
  positivity

theorem reserve_step {m : ℕ} (t j : ℕ) (S : Family) (hc : S.card ≤ m) :
    (reserve m t (j-1) (advance S false) + reserve m t (j-1) (advance S true)) / 2 ≤
      reserve m (t+1) j S := by
  obtain ⟨z,hz⟩ := minMass_approx S
  have h : (minMass (advance S false) + minMass (advance S true)) / 2 ≤
      31/32 * minMass S + (m:ℝ) + 1 := by
    have hmc : size S ≤ (m:ℝ) := Nat.cast_le.mpr hc
    linarith only [hz, mass_step z S, hmc,
      minMass_le (center z false) (advance S false),
      minMass_le (center z true) (advance S true)]
  have hp : 0 ≤ (31/32 : ℝ)^(j-1) := by positivity
  have hu : (31/32 : ℝ)^(j-1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ : (31/32 : ℝ)^(j-1) * (31/32) ≤ (31/32 : ℝ)^j := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold reserve
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h hp, hu, mul_le_mul_of_nonneg_right hρ
    (minMass_nonneg S), mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)]

theorem reserve_large {P j : ℕ} (m t : ℕ) (hP : 256 ≤ P) (hj : j ≤ 128)
    (S : Family) (h : (P:ℝ)^20 ≤ minMass S) :
    (P:ℝ)^12 ≤ reserve m t j S := by
  have hp : 256 ≤ (P:ℝ) := by exact_mod_cast hP
  have hr : 1 / 256 ≤ (31 / 32 : ℝ)^j :=
    le_trans (by norm_num : 1/256 ≤ (31/32:ℝ)^128)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
  have hx : 256 * (P:ℝ)^12 ≤ (P:ℝ)^20 := by
    rw [show 20 = 8 + 12 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (hp.trans (le_self_pow₀ (by linarith : 1 ≤ (P:ℝ)) (by decide))) (by positivity)
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ (t:ℝ) * ((m:ℝ)+1) by positivity))
  linarith only [mul_le_mul hr (hx.trans h) (by positivity) (by positivity)]

theorem reserve_down {P : ℕ} (m t : ℕ) (S : Family) (h : (P:ℝ)^12 ≤ minMass S) :
    (P:ℝ)^12 ≤ reserve m t 0 S := by
  unfold reserve
  rw [pow_zero, one_mul]
  exact h.trans (le_add_of_nonneg_right (by positivity))

theorem reserve_initial {P t m : ℕ} (hP : 256 ≤ P) (ht : t ≤ P^6) (hm : m ≤ P^2)
    (S : Family) (h : minMass S ≤ (P:ℝ)^12) :
    reserve m t 128 S ≤ (P:ℝ)^12 / 12 := by
  have hp : 256 ≤ (P:ℝ) := by exact_mod_cast hP
  have hp' : 1 ≤ (P:ℝ) := by linarith
  have h₁ : (31/32:ℝ)^128 * minMass S ≤ 1/32 * (P:ℝ)^12 :=
    mul_le_mul (by norm_num) h (minMass_nonneg _) (by norm_num)
  have h₂ : (t:ℝ) * ((m:ℝ)+1) ≤ 2 * (P:ℝ)^8 := by
    have ht' : (t:ℝ) ≤ (P:ℝ)^6 := by exact_mod_cast ht
    have hm' : (m:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hm
    have hm'' : (m:ℝ)+1 ≤ 2*(P:ℝ)^2 := by
      linarith only [hm', one_le_pow₀ (n:=2) hp']
    rw [show 2 * (P:ℝ)^8 = (P:ℝ)^6 * (2*(P:ℝ)^2) by ring]
    exact mul_le_mul ht' hm'' (by positivity) (by positivity)
  have h₃ : 256 * (P:ℝ)^8 ≤ (P:ℝ)^12 := by
    rw [show 12 = 4 + 8 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (hp.trans (le_self_pow₀ hp' (by decide))) (by positivity)
  unfold reserve
  linarith only [h₁,h₂,h₃, show 0 ≤ (P:ℝ)^8 by positivity]

end Collatz.Block
