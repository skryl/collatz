import Collatz.StrongEmpiricalLedger

/-!
# Power sums of the empirical terminal and component distributions

These are exact properties of the distribution of marks below N.
Recognizing a mark may require arbitrarily late iterates.
-/

namespace Collatz.Barrier.Strong

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

theorem Ledger.power_limit {P : ℕ → ℕ → Prop} {f : ℕ → ℕ}
    (h : Ledger P f) (hr : Rate)
    {p : ℝ} (hp : 9496845/10000000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ i, HasDensity (P i) (a i))
    (ha : Summable (fun i => (a i)^p)) :
    Tendsto (fun N => ∑' i, (sample P N i)^p) atTop (𝓝 (∑' i, (a i)^p)) := by
  let r : ℝ := 96572511/100000000
  obtain ⟨K,hK,ht⟩ := h.new_mass hr (show 9657251/10000000 < r by unfold r; norm_num)
  obtain ⟨C,hC,hc⟩ := labels_card hr
  have hρ : r * (2:ℝ)^(1-p) < 1 := by
    apply lt_of_le_of_lt _ local_gain
    apply mul_le_mul_of_nonneg_left _ (by unfold r; norm_num)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine Empirical.power_limit (by linarith : 0 < p) hl.le
    (by unfold r; norm_num) hρ (fun N i => by unfold sample; positivity) ?_
    hd ha ?_ hC ?_ hK ht
  · intro N q i hi
    exact h.support (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))) hi
  · intro x y hxy
    apply image_subset_image
    exact Icc_subset_Icc le_rfl (Nat.pow_le_pow_right (by decide) hxy)
  intro R
  apply (hc R f h.persistent).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by unfold r; norm_num) R) hC.le

theorem component_ledger : Ledger Component least := by
  refine ⟨fun h => h, least_persistent, ?_⟩
  intro R n i hn hp hi t ht
  exfalso
  have hu : 0 < shortcut^[t] n := by
    clear ht
    induction t with
    | zero => exact hn
    | succ t ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
  apply hi
  refine mem_image.mpr ⟨_, mem_Icc.mpr ⟨hu,ht.1⟩, ?_⟩
  clear hu ht
  induction t with
  | zero => exact hp
  | succ t ih => rw [Function.iterate_succ_apply',least_shortcut,ih]

theorem terminal_ledger : Ledger Member tag := by
  refine ⟨tag_eq, tag_persistent, ?_⟩
  intro R n i hn hp hi
  rcases cover R n hn (member_reaches hp) with ⟨j,hj,hm⟩ | h
  · exact (hi (unique hp hm ▸ hj)).elim
  exact h

theorem component_empirical (h : Rate)
    {p : ℝ} (hp : 9496845/10000000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Tendsto (fun N => ∑' i, ((count (Component i) N : ℝ)/N)^p)
      atTop (𝓝 (∑' i, (a i)^p)) :=
  component_ledger.power_limit h hp hl hd (component_power_sum_of_order h hp hl hd)

theorem terminal_empirical (h : Rate)
    {p : ℝ} (hp : 9496845/10000000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Tendsto (fun N => ∑' i, ((count (Member i) N : ℝ)/N)^p)
      atTop (𝓝 (∑' i, (a i)^p)) :=
  terminal_ledger.power_limit h hp hl hd (terminal_power_sum_of_order h hp hl hd)

end Collatz.Barrier.Strong
