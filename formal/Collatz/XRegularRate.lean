import Collatz.TritReserve
import Collatz.XShapeCount

/-!
# The rate for a translated record with two full blocks
-/

namespace Collatz.Barrier.Strong.X

open Finset Function
open scoped Classical


private theorem trit_length {m f : ℕ} (h : 3^f ≤ 2^(2116*m)) : f ≤ 1336*m := by
  have h' : (3^f)^53 ≤ (3^53)^(1336*m) := by
    calc
      _ ≤ (2^(2116*m))^53 := Nat.pow_le_pow_left h _
      _ ≤ (2^84)^(1336*m) := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  rw [pow_right_comm] at h'
  exact (Nat.pow_le_pow_iff_right (show 1 < (3:ℕ)^53 by decide)).mp h'

private theorem hold :
    (255/100000:ℝ) ≤ (999577/1000000:ℝ)^14014 := by
  have h : (96223/100000:ℝ) ≤ (999577/1000000:ℝ)^91 := by norm_num
  rw [show (14014:ℕ) = 91*154 by decide, pow_mul]
  exact (by norm_num : (255/100000:ℝ) ≤ (96223/100000:ℝ)^154).trans
    (pow_le_pow_left₀ (by norm_num) h _)

private theorem budget {k m u f : ℕ} (hk : k ≤ 14014*m) (hu : u ≤ 1000*m) (h : 3^f ≤ 2^(2116*m)) :
    98^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^f * (Trit.z/2)^(2*(1000*m)) ≤
      ((999577/1000000:ℝ)^k)^4 := by
  refine Trit.comparison (T := (1453/10)^8) hk (by norm_num) (by norm_num)
    (by positivity) (by norm_num) ?_ (by norm_num) hold
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hu) _ (by positivity) (by positivity)
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 101865/100000) (trit_length h)).trans
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (pow_mul _ 167 8).trans_le
    (pow_le_pow_left₀ (by positivity)
      (by norm_num : (101865/100000:ℝ)^167 ≤ 1453/10) _)

theorem card_one {a : Shape} {k m G H u v : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hk' : k < 14000*(m+1)) {lo : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H u v k m G n) :
    (S.card:ℝ) ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^G * (965499/1000000:ℝ)^k) := by
  obtain h | ⟨n,hn⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have ha := hS n hn
  have h₁ := ha.tall k (by omega)
  have h₂ := ha.tall (k+1000*m) le_rfl
  rw [ha.fits.t] at h₁
  rw [ha.fits.last] at h₂
  apply le_trans _ (show 10^30 * ((k:ℝ)+1) * (2^k * 2^(Trit.charge G) * (965499/1000000:ℝ)^k) ≤ _
    by have : Trit.charge G ≤ G := Nat.sub_le ..; gcongr; norm_num)
  exact Trit.cost (by omega) (Nat.cast_nonneg _) (by positivity)
    (by linarith only [Trit.z_le]) h₁ h₂
    (ha.weighted rfl (by positivity) Trit.energy hm hk S hs hS)
    (budget (by omega) ha.le ha.joint)

end Collatz.Barrier.Strong.X
