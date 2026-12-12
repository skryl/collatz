import Collatz.ClockLaw
import Collatz.MeanWindows

/-!
# Windows with different first-visit outcomes
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Mean

private theorem periodic_count (P : ℕ → Prop) {a : ℕ} (hp : Function.Periodic P a) (m : ℕ) :
    count P (a*m) = m * count P a := by
  induction m with
  | zero => simp [count, anchors]
  | succ m ih =>
    let f (n : ℕ) := n+a
    have hs : anchors P (a*(m+1)) =
        anchors P a ∪ (anchors P (a*m)).image f := by
      ext n
      rw [mem_union, mem_image, Nat.mul_succ]
      constructor
      · intro h
        obtain ⟨hl,hu,he⟩ := mem_anchors.mp h
        by_cases hna : n ≤ a
        · exact Or.inl (mem_anchors.mpr ⟨hl,hna,he⟩)
        have h' : P (n-a) := by rw [← hp, Nat.sub_add_cancel (by omega)]; exact he
        exact Or.inr ⟨n-a, mem_anchors.mpr ⟨by omega,by omega,h'⟩,
          Nat.sub_add_cancel (by omega)⟩
      · rintro (h | ⟨x,h,rfl⟩)
        · obtain ⟨hl,hu,he⟩ := mem_anchors.mp h
          exact mem_anchors.mpr ⟨hl, by omega, he⟩
        · obtain ⟨hl,hu,he⟩ := mem_anchors.mp h
          unfold f
          exact mem_anchors.mpr ⟨by omega, by omega, by rw [hp]; exact he⟩
    have hd : Disjoint (anchors P a) ((anchors P (a*m)).image f) := by
      apply disjoint_left.mpr
      intro n hn hn'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn'
      have hh := (mem_anchors.mp hn).2.1
      have hl := (mem_anchors.mp hx).1
      unfold f at hh
      omega
    have hi : Function.Injective f := by
      intro i j h
      exact Nat.add_right_cancel h
    unfold count at *
    rw [hs, card_union_of_disjoint hd, card_image_of_injective _ hi, ih, Nat.succ_mul, add_comm]

private theorem period_loss (P : ℕ → Prop) {X a m : ℕ} (hp : Function.Periodic P a)
    (ha : 0 < a) (hl : X ≤ a*m) (hu : a*m ≤ 2*X) :
    (count P X:ℝ)/X ≤ 2*((count P a:ℝ)/a) := by
  have hc : count P X ≤ m * count P a := by
    rw [← periodic_count P hp m]
    apply card_le_card
    intro n hn
    obtain ⟨h₁,h₂,h₃⟩ := mem_anchors.mp hn
    exact mem_anchors.mpr ⟨h₁,h₂.trans hl,h₃⟩
  by_cases h : X = 0
  · simp [h, show (0:ℝ) ≤ 2 * ((count P a:ℝ)/a) by positivity]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : count P X * a ≤ 2*count P a*X := by
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [show m*count P a*a = count P a*(a*m) by ring, mul_right_comm, mul_comm (2*X)]
    exact Nat.mul_le_mul_left _ hu
  exact_mod_cast h₁

private theorem merger_term :
    ∃ K : ℝ, 0 < K ∧ ∀ X ≥ 4, ∀ D : ℕ,
      let t := X.log2 / 2
      Real.sqrt X.log2 * ((count (fun n => ¬ BalancedMerger t D n) X : ℝ)/X) ≤
        K * (1 + (D.log2:ℝ)) := by
  obtain ⟨C,hC,ht⟩ := balancedMerger_tail
  refine ⟨4*C,by positivity,?_⟩
  intro X hx D t
  let P := BalancedMerger t D
  let Q := fun n => ¬ P n
  have hx' : X ≠ 0 := by omega
  have hl : 2 ≤ X.log2 := (Nat.le_log2 hx').mpr hx
  have hr : Real.sqrt X.log2 ≤ 2 * Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by exact_mod_cast (show X.log2 ≤ 2^2 * t by unfold t; omega)⟩
  let m := 2^(X.log2+1-t)
  have he : 2^t*m = 2^(X.log2+1) := by
    unfold m t
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hh : X ≤ 2^t*m := he ▸ ((Nat.log2_lt hx').mp (Nat.lt_succ_self _)).le
  have hu : 2^t*m ≤ 2*X := by
    rw [he, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hx')
  have hp : Function.Periodic Q (2^t) :=
    fun n => congrArg Not (balancedMerger_periodic t D n)
  have hb := period_loss Q hp (Nat.two_pow_pos _) hh hu
  have hz : (count P (2^t):ℝ) + (count Q (2^t):ℝ) = 2^t := by
    exact_mod_cast count_complement P (2^t)
  have hq : (count Q (2^t):ℝ) / ((2^t:ℕ):ℝ) =
      1 - (count P (2^t):ℝ) / 2^t := by
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_sub_iff_add_eq, ← add_div, add_comm, hz,
      div_self (by positivity)]
  rw [hq] at hb
  apply (mul_le_mul hr hb (by positivity) (by positivity)).trans
  rw [show ∀ r : ℝ, 2*Real.sqrt t*(2*r) = 4*(Real.sqrt t*r) by intro; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht t D) (by norm_num)

private theorem early_term (R X : ℕ) (hx : 0 < X) :
    Real.sqrt X.log2 * ((2:ℝ)^(R+X.log2/2)/X) ≤ 2*2^R := by
  let t := X.log2/2
  have hl : (2:ℝ)^t * 2^t ≤ X := by
    rw [← pow_add]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show t+t ≤ X.log2 by unfold t; omega)).trans (Nat.log2_self_le hx.ne')
  have hh : X.log2 ≤ 2*2^t := by
    have hh' : t < 2^t := Nat.lt_two_pow_self
    unfold t at *
    omega
  have hu : Real.sqrt X.log2 ≤ 2*(2:ℝ)^t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hu' : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
    exact (show (X.log2:ℝ) ≤ 2*2^t by exact_mod_cast hh).trans (by nlinarith)
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hx : (0:ℝ) < X), pow_add]
  apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^R * 2^t)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (2:ℝ)*2^R))

/-- If the prefix stays above threshold, a balanced merger gives
identical values for every test phase, including a deadline test. -/
theorem Test.equal {F : ℝ → ℕ → ℝ} {R t D n : ℕ} {a b : ℝ}
    (hf : Test R a b F) (z : ℝ) (hn : 2^(R+t) ≤ n) (hm : BalancedMerger t D n)
    {i : ℕ} (hi : i < D) : F z (n+i) = F z n := by
  obtain ⟨hg,hy⟩ := hm i hi
  rw [hf.iterate z t _ (by omega : 2^(R+t) ≤ n+i), hf.iterate z t n hn, hg, hy]

/-- Agreement on a merged window after the initial segment. -/
def Agrees (R : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t D n, 2^(R+t) ≤ n → BalancedMerger t D n → ∀ i < D, (P (n+i) ↔ P n)

theorem discrepancy_count {R t X D : ℕ} {P : ℕ → Prop}
    (h : Agrees R P) (hd : 1 ≤ D) :
    |(count (Avoids P D) X : ℝ)/X - (count (fun n => ¬ P n) X : ℝ)/X| ≤
      (2:ℝ)^(R+t)/X + (count (fun n => ¬ BalancedMerger t D n) X : ℝ)/X := by
  have hc : count (Avoids P D) X ≤ count (fun n => ¬ P n) X :=
    count_mono fun n _ _ hn => by simpa using hn 0 hd
  have h₁ : count (fun n => n < 2^(R+t)) X ≤ 2^(R+t) := by
    apply le_trans _ (card_range _).le
    exact card_le_card fun n hn => mem_range.mpr (mem_anchors.mp hn).2.2
  have h₂ : count (fun n => ¬ P n) X ≤ count (Avoids P D) X +
      (2^(R+t) + count (fun n => ¬ BalancedMerger t D n) X) := by
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_right h₁ _) _)
    apply le_trans _ (Nat.add_le_add_left (count_or_le _ _ _) _)
    apply le_trans _ (count_or_le _ _ _)
    apply count_mono
    intro n _ _ hn
    by_cases he : n < 2^(R+t)
    · exact Or.inr (Or.inl he)
    by_cases hm : BalancedMerger t D n
    · exact Or.inl (fun i hi => mt (h t D n (le_of_not_gt he) hm i hi).mp hn)
    exact Or.inr (Or.inr hm)
  rw [abs_of_nonpos (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg X))), neg_sub,
    ← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  rw [sub_le_iff_le_add']
  exact_mod_cast h₂

/-- Uniform in the event and its deadline. The only hypothesis is
agreement on balanced mergers which start above the initial strip. -/
theorem discord (R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ≥ 4, ∀ D ≥ 1, ∀ P : ℕ → Prop, Agrees R P →
      Real.sqrt X.log2 *
        |(count (Avoids P D) X : ℝ)/X - (count (fun n => ¬ P n) X : ℝ)/X| ≤
      K * (1 + (D.log2:ℝ)) := by
  obtain ⟨C,hc,h⟩ := merger_term
  refine ⟨2 * 2^R + C,by positivity,?_⟩
  intro X hx D hd P hp
  have hb := discrepancy_count (X := X) (t := X.log2/2) hp hd
  apply (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans
  rw [mul_add, add_mul]
  exact add_le_add ((early_term R X (by omega)).trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity)))) (h X hx D)

theorem short_discord {R : ℕ} (D : ℕ → ℕ) (hd : ∀ X, 1 ≤ D X)
    (hs : Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0))
    (P : ℕ → ℕ → Prop) (hp : ∀ X, Agrees R (P X)) :
    Tendsto (fun X => (count (Avoids (P X) (D X)) X : ℝ)/X -
      (count (fun n => ¬ P X n) X : ℝ)/X) atTop (𝓝 0) := by
  obtain ⟨K,_,h⟩ := discord R
  have hl : Tendsto Nat.log2 atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [bits_atTop.eventually (eventually_ge_atTop (n+1))] with X hx
    exact Nat.le_of_succ_le_succ hx
  have hden : Tendsto (fun X : ℕ => Real.sqrt X.log2) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hl)
  have hone : Tendsto (fun X : ℕ => 1 / Real.sqrt X.log2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun X : ℕ => K * (1 + ((D X).log2 : ℝ)) / Real.sqrt X.log2)
      atTop (𝓝 0) := by
    simpa only [← add_div, ← mul_div_assoc, add_zero, mul_zero] using (hone.add hs).const_mul K
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (4:ℕ), hden.eventually (eventually_gt_atTop (0:ℝ))]
    with X hx hX
  exact (le_div_iff₀' hX).mpr (h X hx (D X) (hd X) _ (hp X))

end Collatz.Clock
