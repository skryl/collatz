import Collatz.AdditiveRegular
import Collatz.ClockAllWidths

/-!
# Fixed-width bands of a clock have vanishing mass

Compare two monotone empirical distribution functions with the same
limiting curve. Shifting the deadline before applying the uniform limit
keeps the argument independent of a modulus of continuity.
-/

namespace Collatz.Additive

open Mean Passage Clock Filter Topology Finset
open scoped Classical

noncomputable def hit (E : ℕ → ℕ → Prop) (k n : ℕ) : ℝ :=
  if E k n then 1 else 0

theorem hit_bound (E : ℕ → ℕ → Prop) (k n : ℕ) :
    hit E k n ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}
  {E : ℕ → ℕ → Prop}

theorem hit_mono (ht : Tracks R a b P s E) {k l : ℕ} (hkl : k ≤ l) (n : ℕ) :
    hit E k n ≤ hit E l n := by
  by_cases hk : E k n
  · obtain ⟨hp,hk'⟩ := (ht.event k n).mp hk
    have hl := (ht.event l n).mpr ⟨hp,hk'.trans (Nat.cast_le.mpr hkl)⟩
    simp only [hit,hk,hl,ite_true,le_refl]
  simpa only [hit,hk,ite_false] using (hit_bound E l n).1

theorem hit_uniform (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) (D : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, |avg N (hit E (k+D)) -
      h * gaussian a b (displacement a b N k)| < ε := by
  have hc : Curve (fun x => h * gaussian a b x) h := by
    simpa only [mul_one] using (gaussian_curve ht.nontrivial).scale hh.1
  let F (n : ℕ) : ℝ := if P n then 1 else 0
  have hlim : Tendsto (fun N => avg N F) atTop (𝓝 h) :=
    (count_iff_avg (fun _ => P) (fun _ => ht.zero) _).mp hp
  refine hc.uniform (A := fun N k => avg N (hit E (k+D)))
    (M := fun N => avg N F) ?_ ?_ ?_ hlim ?_ he
  · intro N k l hkl
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun n _ => hit_mono ht (Nat.add_le_add_right hkl D) n) (by positivity)
  · exact fun N k => (avg_bound N _ (hit_bound E (k+D))).1
  · intro N k
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply sum_le_sum
    intro n _
    unfold F hit
    by_cases hn : P n
    · simp only [hn,ite_true]
      split <;> norm_num
    simp [ht.event, hn]
  · intro t
    let k := fun N => rounded a b t N+D
    have hk : Tendsto (cutoff a b k) atTop (𝓝 t) := by
      have hl := (rounded_cutoff hr t).add (div_sqrt_bits D)
      rw [add_zero] at hl
      apply hl.congr
      intro N
      simp only [cutoff,k,Nat.cast_add]
      ring
    exact (count_iff_avg (fun N => E (k N)) (fun N he => ht.zero
      ((ht.event _ _).mp he).1) _).mp ((ht.law hh hp).transition _ hk)

theorem hit_band (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) (D : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, avg N (hit E (k+D)) - avg N (hit E k) ≤ ε := by
  filter_upwards [hit_uniform ht hh hp hr D (half_pos he),
    hit_uniform ht hh hp hr 0 (half_pos he)] with N h₁ h₂ k
  have hu := (abs_lt.mp (h₁ k)).2
  have hl := (abs_lt.mp (h₂ k)).1
  rw [Nat.add_zero] at hl
  linarith only [hu,hl]

theorem hit_fixed (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) (D : ℕ) :
    Tendsto (fun N => avg N (hit E D)) atTop (𝓝 0) := by
  have hk : Tendsto (fun N => (D:ℝ)/bits N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp bits_atTop)
  exact (count_iff_avg (fun _ => E D) (fun _ he => ht.zero
    ((ht.event _ _).mp he).1) _).mp ((ht.law hh hp).before_rate (fun _ => D) hr hk)

noncomputable def band (E : ℕ → ℕ → Prop) (D k n : ℕ) : ℝ :=
  hit E (k+D) n - if D ≤ k then hit E (k-D) n else 0

theorem band_nonneg (ht : Tracks R a b P s E) (D k n : ℕ) : 0 ≤ band E D k n := by
  unfold band
  rw [sub_nonneg]
  split
  · exact hit_mono ht (by omega) n
  exact (hit_bound E _ _).1

theorem band_small (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) (D : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, (∑ n ∈ range N, band E D k n) ≤ ε*N := by
  filter_upwards [hit_band ht hh hp hr (2*D) he,
    (hit_fixed ht hh hp hr (2*D)).eventually_lt_const he, eventually_ge_atTop 1] with N h₁ h₂ hN k
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ hn).mp
  by_cases hk : D ≤ k
  · have h₃ := h₁ (k-D)
    rw [show k-D+2*D=k+D by omega, avg, avg, ← sub_div, ← sum_sub_distrib] at h₃
    simpa only [band,hk,ite_true] using h₃
  simp only [band,hk,ite_false,sub_zero]
  exact le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun n _ => hit_mono ht (show k+D ≤ 2*D by omega) n) hn.le) h₂.le

end Collatz.Additive
