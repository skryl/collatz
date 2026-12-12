import Collatz.BarrierPassHit
import Collatz.BranchComponents

/-!
# The improved first-landing estimate at limiting densities

The tail includes all branches absent at the low states. It imposes
no cutoff on the peak of a trajectory starting from a low state.
-/

namespace Collatz.Barrier

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

theorem limiting_landing (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ A : Finset ℕ, ∀ h : ℝ,
    HasDensity (BadLanding R A) h →
      h ≤ K * c^R * ((9658895/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  obtain ⟨K,hK,h⟩ := uniform_prior h c hc
  refine ⟨K,hK,?_⟩
  intro R A l hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop ((2:ℕ)^R)] with N hn
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le hn)
  apply (div_le_iff₀ hp).mpr
  exact (h R N hn A).trans_eq (by unfold cost;ring)

/-- The strengthened forward estimate has no lower restriction on R. -/
theorem forward (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ P : ℕ → Prop,
      (∀ n, P n → P (shortcut n)) → (count P X : ℝ) ≤
        K * X * c^R * ((9658895/10000000:ℝ)^R + count P (2^R) / (2:ℝ)^R) := by
  obtain ⟨K,hK,h⟩ := uniform_prior h c hc
  refine ⟨K,hK,?_⟩
  intro R X hX P hp
  apply le_trans _ (h R X hX (anchors P (2^R)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hl,hu,he⟩ := mem_anchors.mp hn
  have hs (i : ℕ) : 0 < shortcut^[i] n ∧ P (shortcut^[i] n) := by
    induction i with
    | zero => exact ⟨hl, he⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨shortcut_pos ih.1, hp _ ih.2⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩, fun i hi =>
    mem_anchors.mpr ⟨(hs i).1,hi.1,(hs i).2⟩⟩

private theorem linear_bound (R : ℕ) (hR : 1 ≤ R) :
    (R:ℝ)+1 ≤ 2*(2*(9658895/10000000:ℝ))^R := by
  induction R, hR using Nat.le_induction with
  | base => norm_num
  | succ R hR ih =>
    rw [Nat.cast_succ,pow_succ]
    have : (1:ℝ) ≤ R := by exact_mod_cast hR
    linarith

theorem powers_bound (R : ℕ) (hR : 1 ≤ R) :
    ((powers R).card:ℝ) / 2^R ≤ 2*(9658895/10000000:ℝ)^R := by
  have hs : (powers R).card ≤ R+1 := card_image_le.trans (card_range _).le
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow,mul_comm (9658895/10000000:ℝ)]
  exact le_trans (by exact_mod_cast hs) (linear_bound R hR)

theorem mass_tail (h : Rate) (r : ℝ) (hr : 9658895/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ, ∀ b : ℝ,
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches b →
      b - (∑ j ∈ tags (2^R), a j) ∈ Set.Icc (0:ℝ) (K*r^R) := by
  let c := r / (9658895/10000000)
  have hc : 1 < c := by dsimp [c]; linarith
  obtain ⟨K,hK,h⟩ := limiting_landing h c hc
  refine ⟨3*K,by positivity,?_⟩
  intro R hR a b ha hb
  have ht := density_union ha (fun _ _ _ => unique) (tags (2^R))
  obtain ⟨l,_,hl⟩ := landing_density R (powers R)
  refine ⟨sub_nonneg.mpr (Branch.density_mono ht hb (fun _ _ ⟨_,_,hm⟩ => member_reaches hm)),?_⟩
  have he := density_cover hb ht hl (cover R)
  have hp := h R _ l hl
  have hmul : c * (9658895/10000000) = r := by dsimp [c]; ring
  have hu := mul_le_mul_of_nonneg_left (powers_bound R (by omega)) (show 0 ≤ K*c^R by positivity)
  rw [← hmul,mul_pow]
  linarith only [he,hp,hu]

private theorem all_components : HasDensity (fun n => ∃ j, Component j n) 1 := by
  have hc (N : ℕ) : count (fun n => ∃ j, Component j n) N = N := by
    simp [count,anchors,Component]
  unfold HasDensity
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [hc,div_self (by positivity : (N:ℝ) ≠ 0)]

theorem component_tail (h : Rate) (r : ℝ) (hr : 9658895/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
    (∀ m, HasDensity (Component m) (a m)) →
    1 - (∑ m ∈ range (2^R+1), a m) ∈ Set.Icc (0:ℝ) (K*r^R) := by
  let c := r / (9658895/10000000)
  have hc : 1 < c := by dsimp [c]; linarith
  obtain ⟨K,hK,h⟩ := limiting_landing h c hc
  refine ⟨K,hK,?_⟩
  intro R _hR a ha
  have ht := density_union ha (fun _ _ _ he he' => Eq.trans (Eq.symm he) he') (range (2^R+1))
  obtain ⟨l,_,hl⟩ := landing_density R ∅
  refine ⟨sub_nonneg.mpr (Branch.density_mono ht all_components
    (fun _ _ ⟨_,_,hm⟩ => ⟨_,hm⟩)),?_⟩
  have he : 1 ≤ (∑ m ∈ range (2^R+1), a m) + l := by
    apply density_cover all_components ht hl
    intro n _ _
    by_cases hm : least n ≤ 2^R
    · exact Or.inl ⟨least n,mem_range.mpr (by omega),rfl⟩
    right
    intro i hi
    have he : least (shortcut^[i] n) = least n := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',least_shortcut,ih]
    have hl' := (least_le _).trans hi.1
    rw [he] at hl'
    exact (hm hl').elim
  have hu := h R _ l hl
  simp only [card_empty,Nat.cast_zero,zero_div,add_zero,mul_assoc,← mul_pow] at hu
  rw [show c*(9658895/10000000) = r by dsimp [c]; ring] at hu
  linarith

end Collatz.Barrier
