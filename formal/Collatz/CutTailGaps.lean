import Collatz.CutTailLimit

/-!
# Runs of clean relative counts simultaneously across depths and lengths
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

/-- L consecutive relative counts, starting at s, have only the two
allowed residuals throughout all depths up to A and all lengths. -/
def Clear (A L s : ℕ) : Prop :=
  ∀ u ∈ Ico s (s+L), ∀ a : ℕ, 0 < a → a ≤ A → ∀ k : ℕ, Clean a k (a+u)

noncomputable def starts (A L U : ℕ) :=
  (range (U-L)).filter fun s => Clear A L s

private theorem cover_start {A L U s : ℕ} (hs : s < U-L) (h : ¬ Clear A L s) :
    ∃ p ∈ exceptions A U, s ∈ Ico (p.1+1-L) (p.1+1) := by
  unfold Clear Clean at h
  push Not at h
  obtain ⟨u,hu,a,ha,hA,k,y,hy,h₁,h₂⟩ := h
  obtain ⟨x,j,hx,_,_,he⟩ := residual_of_shared ha hy
  rw [Nat.add_sub_cancel_left] at h₁ h₂
  have hp := Bias.iter_pos hx.1 j
  obtain ⟨hl,hr⟩ := mem_Ico.mp hu
  refine ⟨(u,shortcut^[j] x),⟨by dsimp; omega,by dsimp; omega,a,ha,hA,k,?_⟩,?_⟩
  · unfold Observed
    rwa [← he]
  · simp only [mem_Ico]; omega

theorem missing_bound (A L U : ℕ) :
    U ≤ (starts A L U).card + L*(exceptions A U).ncard + L := by
  let E := (exceptions_finite A U).toFinset
  let I (p : ℕ × ℕ) := Ico (p.1+1-L) (p.1+1)
  have hu : range (U-L) ⊆ starts A L U ∪ E.biUnion I := by
    intro s hs
    by_cases h : Clear A L s
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,h⟩))
    obtain ⟨p,hp,hi⟩ := cover_start (A:=A) (U:=U) (mem_range.mp hs) h
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p,Set.Finite.mem_toFinset _ |>.mpr hp,hi⟩))
  have hb : (E.biUnion I).card ≤ L*(exceptions A U).ncard := by
    calc
      _ ≤ ∑ p ∈ E, (I p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ E, L := by
        apply sum_le_sum
        intro p _
        simp only [I,Nat.card_Ico]
        omega
      _ = L*(exceptions A U).ncard := by
        rw [Set.ncard_eq_toFinset_card _ (exceptions_finite A U),sum_const,nsmul_eq_mul,mul_comm]
        exact rfl
  have ht := (card_le_card hu).trans (card_union_le _ _)
  rw [card_range] at ht
  omega

theorem DensityRate.runs {ρ : ℝ} (hr : DensityRate ρ)
    {A : ℕ → ℕ} (hA : Slow A)
    {L : ℕ} {δ : ℝ} (hd : δ + L*ρ < 1) :
    ∀ᶠ U : ℕ in atTop, δ*U < ((starts (A U+1) L U).card:ℝ) := by
  obtain ⟨C,_,h⟩ := hr
  have he := (Tendsto.const_mul ((L:ℝ)*C) hA).add
    (tendsto_const_nhds.div_atTop (a := (L:ℝ)) tendsto_natCast_atTop_atTop)
  rw [mul_zero,add_zero] at he
  filter_upwards [he.eventually_lt_const (sub_pos.mpr hd),eventually_gt_atTop (0:ℕ)] with U hu hU
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (Nat.cast_pos.mpr hU)] at hu
  have hc := mul_le_mul_of_nonneg_left (h (A U) U) (Nat.cast_nonneg (α:=ℝ) L)
  have ht : (U:ℝ) ≤ (starts (A U+1) L U).card +
      (L:ℝ)*(exceptions (A U+1) U).ncard + L := by exact_mod_cast missing_bound (A U+1) L U
  linarith only [hc,ht,hu]

theorem density_clear {M : ℕ} (hM : 0 < M)
    (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) {A : ℕ → ℕ} (hA : Slow A)
    {L : ℕ} {δ : ℝ} (hd : δ + L*rate M < 1) :
    ∀ᶠ U : ℕ in atTop, δ*U < ((starts (A U+1) L U).card:ℝ) :=
  DensityRate.runs (ρ:=rate M) (depth_bound hM hm) hA hd

theorem verified_clear {A : ℕ → ℕ} (hA : Slow A) :
    ∀ᶠ U : ℕ in atTop, U < 2100 * (starts (A U+1) 735 U).card := by
  have h := density_clear (M:=8194) (by decide) (@Phase.reaches_small) hA
    (L:=735) (δ:=1/2100) (by norm_num [rate])
  filter_upwards [h] with U hu
  exact_mod_cast (show (U:ℝ) < 2100*((starts (A U+1) 735 U).card:ℝ) by linarith)

theorem DensityRate.exists_run {ρ : ℝ} (hr : DensityRate ρ)
    {L : ℕ} (hl : L*ρ < 1)
    (A K : ℕ) : ∃ s ≥ K, Clear A L s := by
  let δ := (1-L*ρ)/2
  have hd : 0 < δ := by unfold δ; linarith
  have h := hr.runs (slow_fixed A) (L:=L) (δ:=δ) (by unfold δ; linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt ((K:ℝ)/δ)
  obtain ⟨U,hU,hu⟩ := (h.and (eventually_ge_atTop N)).exists
  have hc : K < (starts (A+1) L U).card := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    exact ((div_lt_iff₀' hd).mp (hN.trans_le (Nat.cast_le.mpr hu))).trans hU
  have ht : ¬ starts (A+1) L U ⊆ range K := fun hs =>
    hc.not_ge ((card_le_card hs).trans (card_range K).le)
  obtain ⟨s,hs,hs'⟩ := not_subset.mp ht
  refine ⟨s,Nat.le_of_not_gt (fun h => hs' (mem_range.mpr h)),?_⟩
  intro u hu a ha hA
  exact (mem_filter.mp hs).2 u hu a ha (by omega)

theorem long_gaps {M : ℕ} (hM : 0 < M)
    (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) {L : ℕ} (hl : L*rate M < 1)
    (A K : ℕ) : ∃ s ≥ K, Clear A L s :=
  DensityRate.exists_run (ρ:=rate M) (depth_bound hM hm) hl A K

theorem verified_gaps (A K : ℕ) : ∃ s ≥ K, Clear A 735 s :=
  long_gaps (M:=8194) (by decide) (@Phase.reaches_small) (by norm_num [rate]) A K

/-- Requiring all run lengths instead of 735 is equivalent to Collatz. -/
theorem all_gaps_iff : (∀ L A K : ℕ, ∃ s ≥ K, Clear A L s) ↔ Conjecture := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨A,P,hP⟩ := persistent hf
    obtain ⟨κ,hκ,h₂,he⟩ := Carry.root_exists
    obtain ⟨D,hD⟩ := hP (by linarith : 1 < κ) he h₂
    obtain ⟨s,_,hs⟩ := h (P+1) (A+1) 0
    obtain ⟨v,hv,z,hz,_,hp⟩ := hD s
    obtain ⟨k,hk⟩ := exists_nat_gt (2*(A+1:ℕ)+(233/147)*(s:ℝ)+D)
    have ht := hs v (mem_Ico.mpr (by have := mem_Icc.mp hv; omega)) (A+1)
      (by omega) le_rfl k _ (hp (A+1) k (by omega) hk.le)
    rw [Nat.add_sub_cancel_left] at ht
    omega
  · intro hc L A K
    have hh (b : ℕ) : ∃ U, 0 < b → ∀ u ≥ U, ∀ k, Clean b k (b+u) := by
      by_cases hb : 0 < b
      · obtain ⟨U,hU⟩ := resolved_endpoint hb (fun x hx => hc x hx.1)
        refine ⟨U,fun _ u hu k y hy => ?_⟩
        rw [Nat.add_sub_cancel_left]
        exact hU u hu k y hy
      exact ⟨0,fun h => (hb h).elim⟩
    choose B hB using hh
    refine ⟨K+(range (A+1)).sup B,by omega,?_⟩
    intro u hu b hb hA
    have h₀ : B b ≤ (range (A+1)).sup B := le_sup (mem_range.mpr (by omega))
    have h₁ := (mem_Ico.mp hu).1
    exact hB b hb u (by omega)

end Collatz.Cut.Tail
