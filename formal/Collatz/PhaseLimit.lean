import Collatz.PhaseBalance
import Collatz.MeanApplication

/-!
# Exact phase densities

The support and every part of its phase partition may vary with the
sample size. The periods and the threshold for the shift law are fixed.
-/

namespace Collatz.Phase

open Finset Filter Topology Passage
open scoped Classical

theorem moving_density (P : ℕ → ℕ → Prop) (h : ℝ) :
    Tendsto (fun N => (count (P N) N : ℝ)/N) atTop (𝓝 h) ↔
    Tendsto (fun N => avg N (Mean.flag (P N))) atTop (𝓝 h) := by
  have hu : Tendsto (fun N : ℕ => 1 / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz := squeeze_zero (fun N => div_nonneg (Mean.flag_bound (P N) N).1 (Nat.cast_nonneg N))
    (fun N => div_le_div_of_nonneg_right (Mean.flag_bound (P N) N).2 (Nat.cast_nonneg N)) hu
  simp only [Mean.count_eq_avg]
  constructor
  · intro hh
    simpa using hh.sub hz
  · intro hh
    simpa using hh.add hz

theorem gated_count {B d e a b : ℕ} (hd : 0 < d) (he : 0 < e)
    (P : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ N z j k n, B ≤ n →
      (F N z (j+1) (k+n%2) n ↔ F N (z+(a+b*(n%2))) j k (shortcut n)))
    (period : ∀ N z j k n, F N z (j+d) k n ↔ F N z j k n)
    (period' : ∀ N z j k n, F N z j (k+e) n ↔ F N z j k n)
    (close : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i z j k,
      |avg N (Mean.flag (F i (z+t) j k)) - avg N (Mean.flag (F i z j k))| ≤ ε)
    (total : ∀ N n, 0 < n →
      (∑ j ∈ range d, ∑ k ∈ range e, Mean.flag (F N 0 j k) n) = Mean.flag (P N) n)
    {h : ℝ} (hp : Tendsto (fun N => (count (P N) N : ℝ)/N) atTop (𝓝 h))
    (j k : ℕ → ℕ) :
    Tendsto (fun N => (count (F N 0 (j N) (k N)) N : ℝ)/N) atTop (𝓝 (h/(d*e))) := by
  let G := fun N z j k => Mean.flag (F N z j k)
  have hf : Family (B+1) d e a b G := by
    refine ⟨hd,he,fun _ _ _ _ => Mean.flag_bound _,?_,?_,?_,close⟩
    · intro N
      refine ⟨range (B+1),by simp,?_⟩
      intro n hn z i r
      have hB : B+1 ≤ n := Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
      have hpos : 0 < n := by omega
      simp only [G, Mean.flag, hpos, shortcut_pos hpos, step N z i r n (by omega)]
    · intro N z i r
      funext n
      simp only [G, Mean.flag, period]
    · intro N z i r
      funext n
      simp only [G, Mean.flag, period']
  have hsum (N : ℕ) :
      (fun n => ∑ i ∈ range d, ∑ r ∈ range e, G N 0 i r n) = Mean.flag (P N) := by
    funext n
    cases n with
    | zero => simp [G, Mean.flag]
    | succ n => exact total N _ (by omega)
  have hz : Tendsto (fun N => avg N (G N 0 (j N) (k N)) -
        avg N (Mean.flag (P N)) / (d*e)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N₀,h₀⟩ := hf.balance (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N₀] with N hn
    have hh := h₀ N hn N 0 (j N) (k N)
    rw [hsum] at hh
    rw [Real.dist_eq, sub_zero]
    exact hh.trans_lt (half_lt_self hε)
  apply (moving_density (fun N => F N 0 (j N) (k N)) _).mpr
  simpa only [G, sub_add_cancel, zero_add] using
    hz.add (((moving_density _ _).mp hp).div_const ((d:ℝ)*e))

theorem moving_count {B d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (P : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ N j k n, B ≤ n → (F N (j+1) (k+n%2) n ↔ F N j k (shortcut n)))
    (period : ∀ N j k n, F N (j+d) k n ↔ F N j k n)
    (period' : ∀ N j k n, F N j (k+e) n ↔ F N j k n)
    (total : ∀ N n, 0 < n →
      (∑ j ∈ range d, ∑ k ∈ range e, Mean.flag (F N j k) n) = Mean.flag (P N) n)
    {h : ℝ} (hp : Tendsto (fun N => (count (P N) N : ℝ)/N) atTop (𝓝 h))
    (j k : ℕ → ℕ) :
    Tendsto (fun N => (count (F N (j N) (k N)) N : ℝ)/N) atTop (𝓝 (h/(d*e))) := by
  refine gated_count (B := B) (a := 0) (b := 0) hd he P (fun i _ => F i)
    (fun i _ => step i) (fun i _ => period i) (fun i _ => period' i) ?_ total hp j k
  intro t ε hε
  exact ⟨0,fun _ _ _ _ _ _ => by simpa using hε.le⟩

theorem joint_count {B d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (P : ℕ → Prop) (F : ℕ → ℕ → ℕ → Prop)
    (step : ∀ j k n, B ≤ n → (F (j+1) (k+n%2) n ↔ F j k (shortcut n)))
    (period : ∀ j k n, F (j+d) k n ↔ F j k n)
    (period' : ∀ j k n, F j (k+e) n ↔ F j k n)
    (total : ∀ n, 0 < n → (∑ j ∈ range d, ∑ k ∈ range e, Mean.flag (F j k) n) = Mean.flag P n)
    {h : ℝ} (hp : Mean.HasDensity P h) (j k : ℕ → ℕ) :
    Tendsto (fun N => (count (F (j N) (k N)) N : ℝ)/N) atTop (𝓝 (h/(d*e))) := by
  exact moving_count (B := B) hd he (fun _ => P) (fun _ => F)
    (fun _ => step) (fun _ => period) (fun _ => period') (fun _ => total) hp j k

theorem uniform_count {B d : ℕ} (hd : 0 < d) (P : ℕ → Prop) (F : ℕ → ℕ → Prop)
    (step : ∀ j n, B ≤ n → (F (j+1) n ↔ F j (shortcut n)))
    (period : ∀ j n, F (j+d) n ↔ F j n)
    (total : ∀ n, 0 < n → (∑ j ∈ range d, Mean.flag (F j) n) = Mean.flag P n)
    {h : ℝ} (hp : Mean.HasDensity P h) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (F (j N)) N : ℝ)/N) atTop (𝓝 (h/d)) := by
  simpa only [Nat.cast_one, mul_one] using
    joint_count (B := B) hd (show 0 < 1 by decide) P (fun i _ => F i)
      (fun i _ => step i) (fun i _ => period i) (fun _ _ _ => Iff.rfl)
      (fun n hn => by simpa only [sum_range_one] using total n hn) hp j (fun _ => 0)

end Collatz.Phase
