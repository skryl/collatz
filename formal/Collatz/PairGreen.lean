import Collatz.Valuation
import Collatz.Pair

/-!
# A discrete potential for the time spent in an interval of count gaps

Each site j contributes its holding bound times twice the function
min(k - lo, j - lo). Its negative second difference pays exactly the
cost of that site. We will use both initial and translated intervals.
-/

namespace Collatz.Pair

open Finset

private def greenNat (lo hi k : ℕ) : ℕ :=
  ∑ j ∈ Ioc lo hi, 2 * min (k - lo) (j - lo) * (v j + 2)

noncomputable def green (lo hi k : ℕ) : ℝ := greenNat lo hi k

theorem green_nonneg (lo hi k : ℕ) : 0 ≤ green lo hi k := Nat.cast_nonneg _

private theorem greenNat_le (lo hi k : ℕ) :
    greenNat lo hi k ≤ (k - lo) * (2 * ∑ j ∈ Ioc lo hi, (v j + 2)) := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc, mul_comm (k - lo)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (min_le_left _ _))

theorem green_le_initial (H k : ℕ) : green 0 H k ≤ 9 * H * k := by
  have h := (greenNat_le 0 H k).trans (Nat.mul_le_mul_left _ (sum_holding_initial_le H))
  rw [Nat.sub_zero, mul_comm k] at h
  unfold green
  exact_mod_cast h

theorem green_le (lo L k : ℕ) :
    green lo (lo + L) k ≤ (↑(k - lo) : ℝ) *
      (9 * (L : ℝ) + 1 + 2 * (Nat.log 2 (lo + L) : ℝ)) := by
  unfold green
  exact_mod_cast (greenNat_le lo (lo + L) k).trans
    (Nat.mul_le_mul_left _ (sum_holding_le lo L))

private theorem greenNat_diff {lo hi k : ℕ} (hlo : lo < k) (hhi : k ≤ hi) :
    greenNat lo hi (k+1) + greenNat lo hi (k-1) + 2 * (v k + 2) =
      2 * greenNat lo hi k := by
  have hδ : (∑ j ∈ Ioc lo hi, if k = j then 2 * (v j + 2) else 0) = 2 * (v k + 2) := by
    simp [mem_Ioc.mpr ⟨hlo, hhi⟩]
  unfold greenNat
  rw [← hδ, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hlj := (mem_Ioc.mp hj).1
  split
  · rename_i h
    subst j
    rw [← add_mul, ← add_mul, ← mul_assoc]
    exact congrArg (fun a => a * (v k + 2)) (by omega)
  · rw [add_zero, ← add_mul, ← mul_assoc]
    exact congrArg (fun a => a * (v j + 2)) (by omega)

theorem green_diff {lo hi k : ℕ} (hlo : lo < k) (hhi : k ≤ hi) :
    (green lo hi (k+1) + green lo hi (k-1)) / 2 + ((v k : ℝ) + 2) =
      green lo hi k := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (greenNat_diff hlo hhi)
  push_cast at h
  unfold green
  linarith

end Collatz.Pair
