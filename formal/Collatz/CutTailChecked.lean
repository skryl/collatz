import Collatz.DropTransfer
import Collatz.CutTailGaps

/-!
# Consequences of the verified first drops through 16777217
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

theorem checked_count (A U : ℕ) :
    ((exceptions (A+1) U).ncard : ℝ) ≤
      initial 16777218 + budget (horizon A U) A 16777218 :=
  count_bound_of_check (by decide) (@Drop.reaches_checked) A U

theorem checked_density {A : ℕ → ℕ} (hA : Slow A) :
    ∀ᶠ U : ℕ in atTop, 1505389 * (exceptions (A U+1) U).ncard < U := by
  have h := density_bound (M:=16777218) (by decide) (@Drop.reaches_checked) hA
    (c:=1/1505389) (by norm_num [rate])
  filter_upwards [h] with U hu
  exact_mod_cast (show 1505389*((exceptions (A U+1) U).ncard:ℝ)<U by linarith)

theorem checked_clear {A : ℕ → ℕ} (hA : Slow A) :
    ∀ᶠ U : ℕ in atTop, U < 3700000 * (starts (A U+1) 1505389 U).card := by
  have h := density_clear (M:=16777218) (by decide) (@Drop.reaches_checked) hA
    (L:=1505389) (δ:=1/3700000) (by norm_num [rate])
  filter_upwards [h] with U hu
  exact_mod_cast (show (U:ℝ) < 3700000*((starts (A U+1) 1505389 U).card:ℝ) by linarith)

theorem checked_gaps (A K : ℕ) : ∃ s ≥ K, Clear A 1505389 s :=
  long_gaps (M:=16777218) (by decide) (@Drop.reaches_checked) (by norm_num [rate]) A K

end Collatz.Cut.Tail
