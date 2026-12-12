import Collatz.CutTailSurvival
import Collatz.CutTailStrong
import Collatz.DropTransfer

/-!
# Long clean runs from the strengthened inverse and survival bounds
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

theorem four_price : RootPrice 4 := by
  intro a x hx
  apply (roots_strong a hx).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem survival_density : DensityRate (survivalRate 4 16777218) :=
  survival_rate (by norm_num) four_price (by decide) (@Drop.reaches_checked)

theorem precise_rate : survivalRate 4 16777218 =
    56663653361764879 / 1609099000501612200000000 := by
  norm_num [survivalRate, momentCap]

theorem rare_residuals {A : ℕ → ℕ} (hA : Slow A) :
    ∀ᶠ U : ℕ in atTop, 28397374 * (exceptions (A U+1) U).ncard < U := by
  have h := survival_density.density hA (c:=1/28397374) (by rw [precise_rate]; norm_num)
  filter_upwards [h] with U hu
  exact_mod_cast (show 28397374*((exceptions (A U+1) U).ncard:ℝ)<U by linarith)

theorem frequent_runs {A : ℕ → ℕ} (hA : Slow A) :
    ∀ᶠ U : ℕ in atTop, U < 37000000 * (starts (A U+1) 28397374 U).card := by
  have h := survival_density.runs hA (L:=28397374) (δ:=1/37000000)
    (by rw [precise_rate]; norm_num)
  filter_upwards [h] with U hu
  exact_mod_cast (show (U:ℝ) < 37000000*((starts (A U+1) 28397374 U).card:ℝ) by linarith)

theorem long_runs (A K : ℕ) : ∃ s ≥ K, Clear A 28397374 s :=
  survival_density.exists_run (by rw [precise_rate]; norm_num) A K

end Collatz.Cut.Tail
