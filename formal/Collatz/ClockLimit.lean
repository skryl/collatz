import Collatz.ClockIteration

/-!
# The characteristic function of a clock on an invariant set
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


/-- Data for a clock retained only on the selected trajectories.
The increment formula need hold only above a fixed threshold. -/
structure Additive (R : ℕ) (a b : ℝ) (P : ℕ → Prop) (s : ℕ → ℝ) : Prop where
  invariant : ∀ n, 2^R < n → (P n ↔ P (shortcut n))
  shift : ∀ n, 2^R < n → P n → s n = s (shortcut n) + (a+b*(n%2 : ℕ))

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}

private theorem strip {N₀ V N : ℕ} (hV : N₀+1 ≤ V) (hn : 0 < N) (hl : V ≤ bits N) :
    N₀ ≤ N ∧ N ≤ 2^bits N := by
  unfold bits at hl
  have h₀ : N₀ ≤ N.log2 := by omega
  exact ⟨(h₀.trans Nat.lt_two_pow_self.le).trans (Nat.log2_self_le hn.ne'),
    ((Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)).le⟩

/-- For fixed scaled frequency the mean of the bounded test converges
to its Gaussian prediction. The base rank can depend on the tolerance. -/
theorem Additive.wave_limit (hs : Additive R a b P s)
    (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : Tendsto (fun N => avg N (fun n => if P n then 1 else 0)) atTop (𝓝 h))
    (w θ : ℝ) :
    Tendsto (fun N => let u := w/Real.sqrt (bits N)
      avg N (wave P s u (θ-u*rate a b*bits N))) atTop (𝓝 (model h (damping a b) w 1 θ)) := by
  let B := |w|+1
  obtain ⟨D,hd,V₀,hD⟩ := iteration a b hh (show 0 < B by unfold B; positivity)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N₀,hN₀⟩ := wave_base P s (rate a b) _ hh (damping_nonneg a b)
    hp (ε/2) (by positivity)
  have hsmall : Tendsto (fun V : ℕ => D / Real.sqrt V) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨V,hV,hv⟩ := ((eventually_ge_atTop (V₀+R+N₀+1)).and
    (hsmall.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/2)))).exists
  obtain ⟨δ,hδ,hbase⟩ := hN₀ V
  change D / Real.sqrt V < ε/2 at hv
  have hδ' := Metric.tendsto_nhds.mp (div_sqrt_bits w) δ hδ
  filter_upwards [hδ', bits_atTop.eventually (eventually_ge_atTop V),
    eventually_ge_atTop (1:ℕ)] with N hsmall' hl hn
  let u := w/Real.sqrt (bits N)
  have hu : |u| ≤ δ := by simpa only [Real.dist_eq, sub_zero] using hsmall'.le
  have hb : 0 < (bits N : ℝ) := Nat.cast_pos.mpr (bits_pos N)
  have hu' : |u| * Real.sqrt (bits N) ≤ B := by
    unfold u
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hb),
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hb).ne']
    unfold B
    linarith
  have h₀ : ∀ Y : ℕ, 0 < Y → V ≤ bits Y → bits Y ≤ 2*V → ∀ φ : ℝ,
      discrepancy (wave P s u) h (damping a b) (rate a b) u Y φ ≤ ε/2 := by
    intro Y hp' hl' hu'' φ
    obtain ⟨hy,hY⟩ := strip (by omega : N₀+1 ≤ V) hp' hl'
    exact hbase Y hy _ hu'' hY _ φ hu
  have herr := hD V (by omega) R (by omega) _ u _ (by positivity)
    (wave_test hs.invariant hs.shift u) h₀ N hn hl hu' θ
  have heq : model h (damping a b) w 1 θ = model h (damping a b) u (bits N) θ := by
    unfold model u
    rw [div_pow, Real.sq_sqrt hb.le, mul_one,
      mul_assoc (damping a b) (w^2/(bits N:ℝ)), div_mul_cancel₀ _ hb.ne']
  rw [Real.dist_eq, heq]
  exact lt_of_le_of_lt herr (by linarith only [hv, show 0 ≤ D/Real.sqrt (bits N) by positivity])

private theorem cosine_identity (P : ℕ → Prop) (s : ℕ → ℝ) (N : ℕ) (c w θ : ℝ) :
    let u := w / Real.sqrt (bits N)
    2 * avg N (wave P s u (θ-u*c*bits N)) - avg N (fun n => if P n then 1 else 0) =
      avg N (fun n => if P n then Real.cos (θ + w * scale c s N n) else 0) := by
  dsimp only
  rw [avg, avg, avg, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  have he : θ - w / Real.sqrt (bits N) * c * bits N + w / Real.sqrt (bits N) * s n =
      θ + w * scale c s N n := by unfold scale; ring
  unfold wave
  rw [he]
  split <;> ring

/-- The limiting trigonometric averages include the success mass h.
No assumption of independence between success and a finite prefix is made. -/
theorem Additive.cos_limit (hs : Additive R a b P s) (hz : ¬ P 0)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : Mean.HasDensity P h) (w θ : ℝ) :
    Tendsto (fun N => avg N (fun n => if P n then
      Real.cos (θ + w * scale (rate a b) s N n) else 0)) atTop
      (𝓝 (h * Real.cos θ * Real.exp (-(variance a b * w ^ 2) / 2))) := by
  have hp' := (count_iff_avg (fun _ => P) (fun _ => hz) h).mp hp
  have ht := ((hs.wave_limit hh hp' w θ).const_mul 2).sub hp'
  have he : 2 * model h (damping a b) w 1 θ - h =
      h * Real.cos θ * Real.exp (-(variance a b * w ^ 2) / 2) := by
    rw [variance_eq, model, show -(2*damping a b*w^2)/2 = -(damping a b*w^2*1) by ring]
    ring
  rw [he] at ht
  exact ht.congr fun N => cosine_identity P s N (rate a b) w θ

end Collatz.Clock
