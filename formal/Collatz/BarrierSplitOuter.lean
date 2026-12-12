import Collatz.BarrierSplitTrip

/-!
# Summing the two exterior words around the split middle block
-/

namespace Collatz.Barrier.Strong.Split

open Finset

private theorem grid_weight (a : ℝ) (ha : 0 ≤ a) (l h : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ v w, 0 ≤ f v w) : ∃ v w,
      (∑ i ∈ range (2^l), ∑ j ∈ range (2^h),
        (a ^ oddInputs l i * a ^ oddInputs h j) * f i j) ≤
          (1+a)^(l+h) * f v w := by
  let grid := range (2^l) ×ˢ range (2^h)
  have hg : grid.Nonempty :=
    ⟨(0, 0), mem_product.mpr ⟨mem_range.mpr (Nat.two_pow_pos _),
      mem_range.mpr (Nat.two_pow_pos _)⟩⟩
  obtain ⟨⟨v, w⟩, _, hmax⟩ := exists_max_image grid (fun z => f z.1 z.2) hg
  have hs (d : ℕ) : (∑ i ∈ range (2^d), a ^ oddInputs d i) ≤ (1+a)^d :=
    Trace.interval_parity_sum d 0 _ (by simp) a ha
  refine ⟨v, w, ?_⟩
  calc
    _ ≤ ∑ i ∈ range (2^l), ∑ j ∈ range (2^h),
        (a ^ oddInputs l i * a ^ oddInputs h j) * f v w := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hmax (i, j) (mem_product.mpr ⟨hi, hj⟩)
    _ = (∑ i ∈ range (2^l), a ^ oddInputs l i) *
        (∑ j ∈ range (2^h), a ^ oddInputs h j) * f v w := by
      rw [sum_mul_sum]
      simp only [sum_mul]
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hs l) (hs h) (sum_nonneg fun _ _ => by positivity) (by positivity))
        (hf v w)

private theorem outer_mass_of (a : ℝ) (ha : 0 ≤ a)
    (P r₁ r₂ s₁ s₂ s₃ L J e l h t : ℕ) (A B : Finset ℕ)
    (S : Finset ℕ) (x y z v w : ℕ → ℕ) (j : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (fun n => (v n, w n, x n, y n, z n)) (S : Set ℕ))
    (hmem : ∀ n ∈ S, v n < 2^l ∧ w n < 2^h ∧ x n ∈ A ∧
      y n ∈ B ∧ z n ∈ ending P e)
    (hct : ∀ n ∈ S, oddInputs l (v n) + oddInputs h (w n) + oddInputs L (x n) +
      oddInputs J (y n) + oddInputs P (z n) = t+e)
    (hsum : ∀ n ∈ S, high P r₁ s₁ L (x n) + high P r₂ s₂ J (y n) +
      high P P s₃ P (z n) = j (v n) (w n)) :
    ∃ d : ℕ, (S.card:ℝ) * a^(t+e) ≤
      (1+a)^(l+h) * (∑ X ∈ A, ∑ Y ∈ B, ∑ Z ∈ ending P e,
        if high P r₁ s₁ L X + high P r₂ s₂ J Y + high P P s₃ P Z = d then
          a^oddInputs L X * a^oddInputs J Y * a^oddInputs P Z else 0) := by
  let F := fun n => (v n, w n, x n, y n, z n)
  let V := range (2^l) ×ˢ (range (2^h) ×ˢ
    (A ×ˢ (B ×ˢ ending P e)))
  have hsub : S.image F ⊆ V := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    simpa only [F, V, mem_product, mem_range] using hmem n hn
  let H := fun i r X Y Z =>
    if high P r₁ s₁ L X + high P r₂ s₂ J Y + high P P s₃ P Z = j i r then
      a^oddInputs L X * a^oddInputs J Y * a^oddInputs P Z else 0
  have hH (i r X Y Z : ℕ) : 0 ≤ H i r X Y Z := by
    dsimp [H]
    split <;> positivity
  let W := fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (a ^ oddInputs l p.1 * a ^ oddInputs h p.2.1) *
    H p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  let M := fun i r => ∑ X ∈ A, ∑ Y ∈ B, ∑ Z ∈ ending P e, H i r X Y Z
  have hM (i r : ℕ) : 0 ≤ M i r :=
    sum_nonneg fun X _ => sum_nonneg fun Y _ => sum_nonneg fun Z _ => hH i r X Y Z
  obtain ⟨i, r, hbound⟩ := grid_weight a ha l h M hM
  refine ⟨j i r, le_trans ?_ hbound⟩
  calc
    _ = ∑ p ∈ S.image F, W p := by
      rw [sum_image (show Set.InjOn F (S : Set ℕ) from hinj)]
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun n hn => ?_
      simp only [W, F, H, hsum n hn, ↓reduceIte, ← hct n hn, pow_add, mul_assoc]
    _ ≤ ∑ p ∈ V, W p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      exact mul_nonneg (by positivity) (hH _ _ _ _ _)
    _ = _ := by
      simp only [W, V, M, H, sum_product, mul_sum]

/-- The charge of the two exterior words is included in the full length k. -/
theorem outer {a C : ℝ} (ha : a = 1709000051/1000000000)
    (hC : 0 < C) (hM : TritEnergy a C)
    (P L J k r f s s₃ t₂ e B₁ B₂ u v D l h t : ℕ)
    (hp : 12 ≤ P) (hP : P ≤ k) (hk : k = l+h+(L+J))
    (h₁ : 2^P ≤ 3^f * 2^D) (hb₁ : B₁ ≤ P*3^f*2^D)
    (hs : NoSmall P r s) (hl : 2^P ≤ 2^u*3^v)
    (hb₂ : B₂ ≤ P*2^u*3^v) (hu : u ≤ J)
    (S : Finset ℕ) (x y z w w' : ℕ → ℕ) (j : ℕ → ℕ → ℕ)
    (hinj : Set.InjOn (fun n => (w n, w' n, x n, y n, z n)) (S : Set ℕ))
    (hmem : ∀ n ∈ S, w n < 2^l ∧ w' n < 2^h ∧ x n ∈ slab L f B₁ ∧
      y n ∈ splitSlab J t₂ B₂ u v ∧ z n ∈ ending P e)
    (hct : ∀ n ∈ S, oddInputs l (w n) + oddInputs h (w' n) + oddInputs L (x n) +
      oddInputs J (y n) + oddInputs P (z n) = t+e)
    (hsum : ∀ n ∈ S, high P (k+P) f L (x n) + high P r s J (y n) +
      high P P s₃ P (z n) = j (w n) (w' n)) :
    ((S.card:ℝ) * a^(t+e))^4 ≤
      (40000*P*C)^2 * 2^D * (1001/1000:ℝ)^u * (101865/100000:ℝ)^(f+v) *
        (1+a)^(4*k+2*P) * (a^e)^2 / 2^(2*P) := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨d, hd⟩ := outer_mass_of a ha₀ P (k+P) r f s s₃ L J e l h t
    (slab L f B₁) (splitSlab J t₂ B₂ u v)
    S x y z w w' j hinj hmem hct hsum
  have hb := triple_bound ha hC hM P L J k r f s s₃ t₂ e B₁ B₂ u v D d hp hP
    h₁ hb₁ hs hl hb₂ hu
  apply (pow_le_pow_left₀ (by positivity) hd 4).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    (0:ℝ) ≤ ((1+a)^(l+h))^4)).trans_eq
  rw [show 4*k+2*P = (l+h)*4 + (4*(L+J)+2*P) by omega,
    pow_add (1+a) ((l+h)*4), pow_mul (1+a) (l+h)]
  ring

end Collatz.Barrier.Strong.Split
