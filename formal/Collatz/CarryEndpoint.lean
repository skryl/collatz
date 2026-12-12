import Collatz.CarryMain
import Collatz.CarryCheap
import Collatz.CarryTransfer

/-!
# Endpoint consequences for the integer inverse problem

At every positive length the maximum minimum lies strictly above the
entropy root. The upper tests give a decidable comparison of a rational
slope with the infimum of those finite ratios.
-/

namespace Collatz.Carry

open Filter
open scoped Topology

theorem worst_gt_length {n : ℕ} (hn : 0 < n) : n < worst n := by
  apply worst_lower
  rw [Nat.choose_self]
  exact (by decide : 1 < 3).trans_le (Nat.le_self_pow hn.ne' 3)

theorem worst_strict {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 1 < x) (he : entropy x = Real.log 3) : x < (worst n : ℝ)/n := by
  have h := worst_gt_length hn
  have hlt : threshold (worst n) n < worst n ^ worst n := by
    by_contra! hle
    have ht := worst_lower (short_count hn h hn hle)
    rw [Nat.mul_div_cancel _ hn] at ht
    exact lt_irrefl _ ht
  have hp : (1:ℝ) < (worst n : ℝ)/n :=
    (one_lt_div (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast h)
  by_contra! hle
  exact ((lt_entropy_iff hn h).mpr hlt).not_ge
    ((entropy_strictMono.monotoneOn hp hx hle).trans_eq he)

theorem rational_cut_of_tests (ht : FiniteTests worst) {a b : ℕ}
    (hb : 0 < b) (hba : b < a) :
    (∃ n : ℕ, 0 < n ∧ worst n * b ≤ a*n) ↔ threshold a b < a^a := by
  constructor
  · rintro ⟨n, hn, hle⟩
    by_contra! h
    exact ((Nat.div_lt_iff_lt_mul hb).mp (worst_lower (short_count hb hba hn h))).not_ge hle
  · intro h
    obtain ⟨L,A,ha,hlt⟩ := admissible_of_gt hb hba h
    have hL : 0 < L := (by decide : 0 < 2).trans_le ha.1
    have hu : A / (L:ℝ) < a / (b:ℝ) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hlt)
    have hd := sub_pos.mpr hu
    obtain ⟨n, hn, hrat⟩ := ((eventually_gt_atTop 0).and (ht.2 L A ha _ hd)).exists
    refine ⟨n, hn, ?_⟩
    have hv : (worst n:ℝ)/n ≤ a/(b:ℝ) := by linarith only [hrat]
    exact_mod_cast (div_le_div_iff₀ (by positivity) (by positivity)).mp hv

/-- Both inputs are finite carry experiments on ordinary integer roots. -/
theorem worst_tests : FiniteTests worst := by
  apply Return.finite_tests _ (@cheap_in_mean)
  intro n
  exact first_small (Return.stage n) (q := Return.radix n) (L := n+1) rfl
    (c := 4*n+14) (by omega) (by norm_num) (by norm_num) (Return.runs n) _ (by positivity)

theorem rational_cut {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    (∃ n : ℕ, 0 < n ∧ worst n * b ≤ a*n) ↔ threshold a b < a^a :=
  rational_cut_of_tests worst_tests hb hba

theorem worst_limit {x : ℝ} (hx : 1 < x) (he : entropy x = Real.log 3) :
    Tendsto (fun n : ℕ => (worst n : ℝ)/n) atTop (𝓝 x) :=
  entropy_limit worst_tests hx he

theorem worst_endpoint :
    ∃ x : ℝ, 8/5 < x ∧ x < 2 ∧ entropy x = Real.log 3 ∧
      Real.log 3 < x * Real.log 2 ∧
      (∀ n : ℕ, 0 < n → x < (worst n : ℝ)/n) ∧
      Tendsto (fun n : ℕ => (worst n : ℝ)/n) atTop (𝓝 x) := by
  obtain ⟨x, hx, hu, he⟩ := root_exists
  have hl := (by norm_num : (1:ℝ) < 8/5).trans hx
  exact ⟨x, hx, hu, he, root_growth hl he, fun _ hn => worst_strict hn hl he,
    worst_limit hl he⟩

end Collatz.Carry
