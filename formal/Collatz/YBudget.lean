import Collatz.TritReserve

/-!
# Cost of stopping the two blocks at a fixed odd count
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function
open scoped Classical


theorem hold :
    (1235/1000000:ℝ) ≤ (999448/1000000:ℝ)^12120 := by
  have h : (945759/1000000:ℝ) ≤ (999448/1000000:ℝ)^101 := by norm_num
  rw [show (12120:ℕ) = 101*120 by decide, pow_mul]
  exact (by norm_num : (1235/1000000:ℝ) ≤ (945759/1000000:ℝ)^120).trans
    (pow_le_pow_left₀ (by norm_num) h _)

private theorem combine {b c : ℝ} (hb : 1 ≤ b) (hc : b ≤ c)
    {u v f P H : ℕ} (hu : u+v ≤ P) (hf : f ≤ H) (hv : v ≤ H) :
    b^u * c^(f+v) ≤ b^P * (c * (c/b))^H := by
  have hb₀ : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hc₀ := hb₀.trans_le hc
  have hcb : 1 ≤ c/b := (one_le_div hb₀).mpr hc
  rw [mul_pow c]
  calc
    _ = b^(u+v) * (c^f * (c/b)^v) := by
      rw [div_pow, pow_add, pow_add]
      field_simp
    _ ≤ _ := by have := hb.trans hc; gcongr

theorem budget_for {c Q : ℝ} {k m u f v N : ℕ} {r : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ Q)
    (hQ : c * (10726/10000000:ℝ)^10 * ((364410/10000)^6 * (3048548/1000000)) ≤ Q^4)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hR : Q ≤ r^N) (hk : k ≤ N*m)
    (hu : u+v ≤ 1000*m) (hf : f ≤ 631*m) (hv : v ≤ 631*m) :
    c^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^(f+v) * (Trit.z/2)^(2*(1000*m)) ≤
      (r^k)^4 := by
  refine Trit.comparison_for (T := (364410/10000)^6 * (3048548/1000000)) hc hk hr hr'
    (by positivity) hq ?_ hQ hR
  apply (combine (by norm_num : (1:ℝ) ≤ 1001/1000)
    (by norm_num : (1001/1000:ℝ) ≤ 101865/100000) hu hf hv).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  let q : ℝ := 101865/100000 * (101865/100000 / (1001/1000))
  have h₁ : q^100 ≤ 364410/10000 := by unfold q; norm_num
  have h₂ : q^31 ≤ 3048548/1000000 := by unfold q; norm_num
  change q^631 ≤ _
  rw [show (631:ℕ) = 100*6+31 by decide, pow_add, pow_mul]
  have hp : 0 < q := by unfold q; norm_num
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) h₂ (by positivity) (by positivity)

theorem budget_of {k m u f v N : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hR : (1235/1000000:ℝ) ≤ r^N) (hk : k ≤ N*m)
    (hu : u+v ≤ 1000*m) (hf : f ≤ 631*m) (hv : v ≤ 631*m) :
    98^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^(f+v) * (Trit.z/2)^(2*(1000*m)) ≤
      (r^k)^4 :=
  budget_for (by norm_num) (by norm_num) (by norm_num) hr hr' hR hk hu hf hv

theorem budget {k m u f v : ℕ} (hk : k ≤ 12120*m)
    (hu : u+v ≤ 1000*m) (hf : f ≤ 631*m) (hv : v ≤ 631*m) :
    98^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^(f+v) * (Trit.z/2)^(2*(1000*m)) ≤
      ((999448/1000000:ℝ)^k)^4 :=
  budget_of (by norm_num) (by norm_num) hold hk hu hf hv

end Collatz.Barrier.Strong.Y
