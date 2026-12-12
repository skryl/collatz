import Collatz.AdditivePairLocal

/-!
# Mean absolute error for two-term products with moving deadlines
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

theorem regular_unit : Regular (fun _ : Unit => (1 : ℕ → ℝ)) := by
  refine ⟨fun _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
  intro a b r ε he
  exact ⟨0,fun N _ _ => by simpa using (by positivity : (0:ℝ) ≤ ε*N)⟩

theorem nested_unit : Nested (fun _ : Unit => (1 : ℕ → ℝ)) :=
  fun _ _ => Or.inl fun _ => le_rfl

private theorem weighted_bound {e : ℕ → ℝ} (he : ∀ t, e t ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    (∑ t ∈ range N, e t)^2 ≤ 2 * ∑ t ∈ range N, ((t+1:ℕ):ℝ)*e t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : ∑ t ∈ range N, e t ≤ (N:ℝ) := by
      simpa using sum_le_sum (s := range N) fun t _ => (he t).2
    rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_one]
    have hb := mul_le_mul_of_nonneg_right h (he N).1
    have hc := mul_le_mul_of_nonneg_left (he N).2 (he N).1
    linarith only [ih,hb,hc,(he N).1]

/-- The normalization uses the actual number of decompositions for each sum. -/
theorem Regular.pair_mean {I J : Type} {f : I → ℕ → ℝ} {g : J → ℕ → ℝ}
    (hf : Regular f) (hg : Regular g) (hF : Nested f) (hG : Nested g)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : ℕ → I) (j : ℕ → J),
      avg N (fun k => localGap k (f (i k)) (g (j k))) ≤ ε := by
  have hd : 0 < ε^2/6 := by positivity
  filter_upwards [eventually_ge_atTop 1, hf.diagonal hg hF hG _ hd,
    hf.diagonal regular_unit hF nested_unit _ hd, hg.diagonal regular_unit hG nested_unit _ hd]
    with N hn h₁ h₂ h₃
  intro i j
  specialize h₁ 1 1 1 0 0 one_pos one_pos one_pos i j
  specialize h₂ 1 1 1 0 0 one_pos one_pos one_pos i (fun _ => ())
  specialize h₃ 1 1 1 0 0 one_pos one_pos one_pos j (fun _ => ())
  simp only [one_mul,add_zero] at h₁ h₂ h₃
  let e := fun k => localGap k (f (i k)) (g (j k))
  have h := weighted_bound (e := e) (fun k => localGap_bound k (hf.bound _) (hg.bound _)) N
  have hw := sum_le_sum (s := range N) fun k hk =>
    localGap_le (mem_range.mp hk) (hf.bound (i k)) (hg.bound (j k))
  rw [sum_add_distrib,sum_add_distrib] at hw
  have hsq : (∑ k ∈ range N, e k)^2 ≤ (ε*N)^2 := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ (add_le_add h₂ h₃))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  exact (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr (le_of_sq_le_sq hsq (by positivity))

theorem Regular.pair_limit {I J : Type} {f : I → ℕ → ℝ} {g : J → ℕ → ℝ}
    (hf : Regular f) (hg : Regular g) (hF : Nested f) (hG : Nested g)
    (i : ℕ → I) (j : ℕ → J) :
    Tendsto (fun N => avg N (fun k => localGap k (f (i k)) (g (j k)))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun N => ha.trans_le
      (avg_bound N _ fun k => localGap_bound k (hf.bound _) (hg.bound _)).1
  · intro b hb
    filter_upwards [hf.pair_mean hg hF hG (b/2) (by positivity)] with N h
    exact lt_of_le_of_lt (h i j) (by linarith)

end Collatz.Additive
