import Collatz.BranchDensity
import Collatz.MeanLanding

/-!
# A finite list of branches captures almost all convergence mass
-/

namespace Collatz.Branch

open Collatz.Mean Finset Filter Topology
open scoped Classical

/-- All possible powers of two at the first landing. -/
def powers (R : ℕ) : Finset ℕ := (range (R+1)).image fun a => 2^a

theorem mem_powers {R n : ℕ} (hn : n ≤ 2^R) (hp : Power n) : n ∈ powers R := by
  obtain ⟨a,rfl⟩ := hp
  refine mem_image.mpr ⟨a,mem_range.mpr ?_,rfl⟩
  exact Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hn)

private theorem linear_bound (R : ℕ) (hR : 1 ≤ R) :
    (R:ℝ)+1 ≤ 2*(2*(9659067/10000000:ℝ))^R := by
  induction R, hR using Nat.le_induction with
  | base => norm_num
  | succ R hR ih =>
    rw [Nat.cast_succ,pow_succ]
    have : (1:ℝ) ≤ R := by exact_mod_cast hR
    linarith

theorem powers_bound (R : ℕ) (hR : 1 ≤ R) :
    ((powers R).card:ℝ) / 2^R ≤ 2*(9659067/10000000:ℝ)^R := by
  have hs : (powers R).card ≤ R+1 := card_image_le.trans (card_range _).le
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow,mul_comm (9659067/10000000:ℝ)]
  exact le_trans (by exact_mod_cast hs) (linear_bound R hR)

noncomputable def tag (n : ℕ) : ℕ :=
  if h : ∃ j, Member j n then Classical.choose h else 0

theorem tag_eq {j n : ℕ} (hm : Member j n) : tag n = j := by
  have hx : ∃ i, Member i n := ⟨j, hm⟩
  rw [tag, dite_eq_left hx]
  exact unique (Classical.choose_spec hx) hm

/-- The list records actual indices at convergent low states.
Its size is controlled even if a low orbit has a very high peak. -/
noncomputable def tags (B : ℕ) : Finset ℕ := (Icc 1 B).image tag

theorem tags_card (B : ℕ) : (tags B).card ≤ B := by
  exact card_image_le.trans (by simp)

theorem cover (R n : ℕ) (hn : 0 < n) (hr : Reaches n) :
    UnionOf Member (tags (2^R)) n ∨ BadLanding R (powers R) n := by
  by_cases h : UnionOf Member (tags (2^R)) n
  · exact Or.inl h
  right
  intro k hk
  have hp : 0 < shortcut^[k] n := by
    clear hk
    induction k with
    | zero => exact hn
    | succ k ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
  obtain ha | ⟨j,hj⟩ := (partition _).mp ((reaches_shortcut_iterate k n).mpr hr)
  · exact mem_powers hk.1 ha
  exact (h ⟨j,mem_image.mpr ⟨_,mem_Icc.mpr ⟨hp,hk.1⟩,tag_eq hj⟩,member_iterate hj⟩).elim

theorem mass_tail (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ, ∀ b : ℝ,
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches b →
      b - (∑ j ∈ tags (2^R), a j) ∈ Set.Icc (0:ℝ) (K*r^R) := by
  let c := r / (9659067/10000000)
  have hc : 1 < c := by dsimp [c]; linarith
  obtain ⟨K,hK,h⟩ := limiting_landing c hc
  refine ⟨3*K,by positivity,?_⟩
  intro R hR a b ha hb
  have ht := density_union ha (fun _ _ _ => unique) (tags (2^R))
  obtain ⟨l,_,hl⟩ := landing_density R (powers R)
  refine ⟨sub_nonneg.mpr (density_mono ht hb (fun _ _ ⟨_,_,hm⟩ => member_reaches hm)),?_⟩
  have he := density_cover hb ht hl (cover R)
  have hp := h R hR _ l hl
  have hmul : c * (9659067/10000000) = r := by dsimp [c]; ring
  have hu := mul_le_mul_of_nonneg_left (powers_bound R (by omega)) (show 0 ≤ K*c^R by positivity)
  rw [← hmul,mul_pow]
  linarith only [he,hp,hu]

theorem branch_sum {a : ℕ → ℝ} {b : ℝ}
    (ha : ∀ j, HasDensity (Member j) (a j)) (hb : HasDensity Reaches b) :
    HasSum a b := by
  apply sum_of_cover ha (fun _ _ _ => unique) hb (fun _ _ => member_reaches)
  intro ε hε
  obtain ⟨K,_,ht⟩ := mass_tail (99/100) (by norm_num)
  have hv : Tendsto (fun R : ℕ => K * (99/100:ℝ)^R) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num))
  obtain ⟨R,hR,hK⟩ := ((eventually_ge_atTop (8:ℕ)).and (hv.eventually (gt_mem_nhds hε))).exists
  refine ⟨tags (2^R),?_⟩
  have := (ht R hR a b ha hb).2
  linarith

end Collatz.Branch
