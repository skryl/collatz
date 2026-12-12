import Collatz.BarrierFourSharp
import Collatz.BarrierBlocks
import Collatz.BarrierExcursion

/-!
# Splitting a balanced collision at the maximum height

A cut after `u` inputs with `v` odd suffix steps gives two independent
congruences. The prefix is constrained modulo `2^u` and the suffix
numerator modulo `3^v`. The product of the two moduli can be chosen
to control the size of the entire numerator.
-/

namespace Collatz.Barrier.Strong

open Finset Function

private theorem offset_of_heights (P x H : ℕ)
    (h : ∀ i ≤ P, 2^i * 3^oddInputs (P-i) (shortcut^[i] x) ≤ H) :
    offset P x ≤ P * H := by
  induction P generalizing x H with
  | zero => simp [offset, oddInputs]
  | succ P ih =>
    have h₀ := h 0 (Nat.zero_le _)
    simp only [pow_zero, one_mul, iterate_zero_apply, Nat.sub_zero] at h₀
    have h₁ : ∀ i ≤ P, 2^i * 3^oddInputs (P-i) (shortcut^[i] (shortcut x)) ≤ H / 2 := by
      intro i hi
      have h₂ := h (i+1) (by omega)
      rw [Nat.add_sub_add_right, iterate_succ_apply, pow_succ, mul_right_comm] at h₂
      exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr h₂
    have h₂ : 2 * offset P (shortcut x) ≤ P*H := by
      calc
        _ ≤ 2 * (P*(H/2)) := Nat.mul_le_mul_left _ (ih _ _ h₁)
        _ = P * (H/2*2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have h₃ : 3^oddInputs P (shortcut x) * (x % 2) ≤ H := by
      apply le_trans _ h₀
      rw [oddInputs]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (x % 2)))
        (show x % 2 ≤ 1 by omega)).trans (by simp)
    rw [first_offset, Nat.succ_mul P H]
    omega

/-- Each word admits a cut with sufficient product of binary and ternary moduli. -/
theorem split_height (P x : ℕ) :
    ∃ u ≤ P, ∃ v ≤ P, oddInputs (P-u) (piece u (P-u) x) = v ∧
      offset P x ≤ P * 2^u * 3^v ∧ 2^P ≤ 2^u * 3^v := by
  let H (i : ℕ) := 2^i * 3^oddInputs (P-i) (shortcut^[i] x)
  obtain ⟨u, hu, h⟩ := exists_max_image (range (P+1)) H (nonempty_range_iff.mpr (by omega))
  have h₁ (i : ℕ) (hi : i ≤ P) := h i (mem_range.mpr (show i < P+1 by omega))
  have h₂ (j y : ℕ) : oddInputs j y ≤ j := by
    induction j generalizing y with
    | zero => simp [oddInputs]
    | succ j ih => rw [oddInputs]; specialize ih (shortcut y); omega
  refine ⟨u, Nat.le_of_lt_succ (mem_range.mp hu), oddInputs (P-u) (shortcut^[u] x),
    le_trans (h₂ _ _) (Nat.sub_le _ _), odd_mod _ _, ?_, ?_⟩
  · rw [mul_assoc]
    exact offset_of_heights P x (H u) h₁
  · simpa [H, oddInputs] using h₁ P le_rfl

/-- The input class of each half recovers the original residue. -/
private theorem split_inj (P u : ℕ) (hu : u ≤ P) :
    Set.InjOn (fun x => (x % 2^u, piece u (P-u) x)) (range (2^P) : Set ℕ) := by
  intro x hx y hy hxy
  have h₁ : x % 2^u = y % 2^u := congrArg Prod.fst hxy
  have h₂ : piece u (P-u) x = piece u (P-u) y := congrArg Prod.snd hxy
  have h₃ : oddInputs P x = oddInputs P y := by
    have h₄ : oddInputs u x = oddInputs u y := by
      rw [← odd_mod u x, h₁, odd_mod]
    calc
      _ = oddInputs u x + oddInputs (P-u) (piece u (P-u) x) := by
        rw [piece_count, Nat.add_sub_of_le hu]
      _ = _ := by rw [h₂, h₄, piece_count, Nat.add_sub_of_le hu]
  have h₄ : offset P x = offset P y := by
    have h₅ : offset u x = offset u y := by
      rw [← offset_mod u x, h₁, offset_mod]
    have h₆ := offset_append u (P-u) x
    rw [Nat.add_sub_of_le hu, h₂, h₅, ← offset_append, Nat.add_sub_of_le hu] at h₆
    exact h₆
  have h₅ (z : ℕ) : 3^oddInputs P z * z + offset P z ≡ 0 [MOD 2^P] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [offset_eq]; exact dvd_mul_right _ _)
  have h₆ := h₅ x
  rw [h₃, h₄] at h₆
  exact (Nat.ModEq.cancel_left_of_coprime (coprime _ _)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h₆.trans (h₅ y).symm))).eq_of_lt_of_lt
    (mem_range.mp hx) (mem_range.mp hy)


private theorem sum_split {A B C : Finset ℕ} {l r : ℕ → ℕ}
    (hi : Set.InjOn (fun x => (l x, r x)) A)
    (hl : ∀ x ∈ A, l x ∈ B) (hr : ∀ x ∈ A, r x ∈ C)
    {F G H : ℕ → ℝ} (hG : ∀ x, 0 ≤ G x) (hH : ∀ x, 0 ≤ H x)
    (h : ∀ x ∈ A, F x ≤ G (l x) * H (r x)) :
    (∑ x ∈ A, F x) ≤ (∑ y ∈ B, G y) * (∑ z ∈ C, H z) := by
  let m (x : ℕ) := (l x, r x)
  have hsub : A.image m ⊆ B ×ˢ C := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨hl x hx, hr x hx⟩
  let f (w : ℕ × ℕ) := G w.1 * H w.2
  calc
    _ ≤ ∑ x ∈ A, f (m x) := sum_le_sum h
    _ = ∑ w ∈ A.image m, f w := (sum_image hi).symm
    _ ≤ ∑ w ∈ B ×ˢ C, f w :=
      sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => mul_nonneg (hG _) (hH _)
    _ = _ := by rw [sum_product, sum_mul_sum]

private theorem sum_split_four {A B C : Finset ℕ} {l r : ℕ → ℕ}
    (hi : Set.InjOn (fun x => (l x, r x)) A)
    (hl : ∀ x ∈ A, l x ∈ B) (hr : ∀ x ∈ A, r x ∈ C)
    {F G H : ℕ → ℕ → ℕ → ℕ → ℝ} (hG : ∀ x y z w, 0 ≤ G x y z w)
    (hH : ∀ x y z w, 0 ≤ H x y z w)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, F x y z w ≤
      G (l x) (l y) (l z) (l w) * H (r x) (r y) (r z) (r w)) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ w ∈ A, F x y z w) ≤
    (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ w ∈ B, G x y z w) *
    (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, H x y z w) := by
  refine sum_split hi hl hr ?_ ?_ fun x hx =>
    sum_split hi hl hr ?_ ?_ fun y hy =>
    sum_split hi hl hr ?_ ?_ fun z hz =>
    sum_split hi hl hr (hG _ _ _) (hH _ _ _) (h x hx y hy z hz)
  all_goals
    intro i
    repeat apply sum_nonneg; intro j _
    first | exact hG _ _ _ _ | exact hH _ _ _ _

private theorem residue_class (n m : ℕ) (h : n.Coprime m) (E : ℤ) :
    ∃ j : ℤ, ∀ y : ℤ, (n:ℤ) ∣ m*y-E → (y-j) % (n:ℤ) = 0 := by
  by_cases hy : ∃ y : ℤ, (n:ℤ) ∣ m*y-E
  · obtain ⟨j,hj⟩ := hy
    refine ⟨j,fun y hy => Int.emod_eq_zero_of_dvd ?_⟩
    have h₁ : (n:ℤ) ∣ m*(y-j) := by
      convert dvd_sub hy hj using 1
      ring
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul,
      Int.natAbs_natCast] at h₁
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact h.dvd_of_dvd_mul_left h₁
  · exact ⟨0,fun y h' => (hy ⟨y,h'⟩).elim⟩


/-- The prescribed signed numerator determines one binary prefix class and
one ternary class for the suffix numerator. The suffix length is allowed to
be zero, as is the prefix length. -/
theorem split_energy (a : ℝ) (ha : a = 1709000051/1000000000)
    (P f u v : ℕ) (hu : u ≤ P)
    (A : Finset ℕ) (hA : A ⊆ range (2^P))
    (hf : ∀ x ∈ A, oddInputs P x = f)
    (hv : ∀ x ∈ A, oddInputs (P-u) (piece u (P-u) x) = v)
    (E : ℤ) {M : ℝ}
    (hM : ∀ j : ℤ, (∑ x ∈ ending (P-u) v, ∑ y ∈ ending (P-u) v,
      ∑ z ∈ ending (P-u) v, ∑ w ∈ ending (P-u) v,
      if ((offset (P-u) x:ℤ) - offset (P-u) y - offset (P-u) z +
          offset (P-u) w - j) % (3:ℤ)^v = 0 then
        a^oddInputs (P-u) x * a^oddInputs (P-u) y *
          a^oddInputs (P-u) z * a^oddInputs (P-u) w else 0) ≤ M) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ w ∈ A,
      if (offset P x:ℤ) - offset P y - offset P z + offset P w = E then
        a^oddInputs P x * a^oddInputs P y * a^oddInputs P z * a^oddInputs P w else 0) ≤
      2 * ((5005/10000:ℝ) * (1+a)^4)^u * M := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  let l (x : ℕ) := x % 2^u
  let r := piece u (P-u)
  have hb (x : ℕ) (hx : x ∈ A) :
      (3:ℤ)^f * l x + offset P x = (2:ℤ)^u *
        (2^(P-u) * (shortcut^[P] x : ℤ) - 3^f * (x / 2^u : ℕ)) := by
    have h₁ : (3:ℤ)^f * x + offset P x = 2^P * (shortcut^[P] x : ℤ) := by
      rw [← hf x hx]
      exact_mod_cast offset_eq P x
    have h₂ : (l x:ℤ) + 2^u * (x / 2^u : ℕ) = x := by
      exact_mod_cast Nat.mod_add_div x (2^u)
    rw [show (2:ℤ)^P = 2^u * 2^(P-u) by rw [← pow_add, Nat.add_sub_of_le hu]] at h₁
    linear_combination h₁ + 3^f * h₂
  have ht (x : ℕ) (hx : x ∈ A) :
      (offset P x:ℤ) = 3^v * (offset u x:ℤ) + 2^u * offset (P-u) (r x) := by
    have h₁ := offset_append u (P-u) x
    rw [Nat.add_sub_of_le hu, hv x hx] at h₁
    exact_mod_cast h₁
  have hw (x : ℕ) : a^oddInputs P x =
      a^oddInputs u (l x) * a^oddInputs (P-u) (r x) := by
    rw [← pow_add, show oddInputs u (l x) = oddInputs u x from odd_mod _ _,
      piece_count, Nat.add_sub_of_le hu]
  obtain ⟨j,hj⟩ := residue_class _ _ (coprime u f) (-E)
  obtain ⟨k,hk⟩ := residue_class _ _ (coprime u v).symm E
  push_cast at hj hk
  apply le_trans _ (mul_le_mul (four_bits_sharp a ha u j) (hM k)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity))
  have hi : Set.InjOn (fun x => (l x,r x)) A :=
    (split_inj P u hu).mono (show (A:Set ℕ) ⊆ range (2^P) from hA)
  refine sum_split_four hi (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos u)))
    (fun x hx => mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),hv x hx⟩)
    (by intros; split_ifs <;> positivity) (by intros; split_ifs <;> positivity) ?_
  intro x hx y hy z hz w hw'
  by_cases he : (offset P x:ℤ) - offset P y - offset P z + offset P w = E
  · have h₁ := hj ((l x:ℤ)-l y-l z+l w) (by
        refine ⟨(2^(P-u) * (shortcut^[P] x : ℤ) - 3^f * (x / 2^u : ℕ))
          - (2^(P-u) * (shortcut^[P] y : ℤ) - 3^f * (y / 2^u : ℕ))
          - (2^(P-u) * (shortcut^[P] z : ℤ) - 3^f * (z / 2^u : ℕ))
          + (2^(P-u) * (shortcut^[P] w : ℤ) - 3^f * (w / 2^u : ℕ)), ?_⟩
        linear_combination hb x hx - hb y hy - hb z hz + hb w hw' - he)
    have h₂ := hk ((offset (P-u) (r x):ℤ) - offset (P-u) (r y) -
          offset (P-u) (r z) + offset (P-u) (r w)) (by
        refine ⟨-((offset u x:ℤ)-offset u y-offset u z+offset u w),?_⟩
        linear_combination he - ht x hx + ht y hy + ht z hz - ht w hw')
    rw [ite_eq_left he, ite_eq_left h₁, ite_eq_left h₂, hw x, hw y, hw z, hw w]
    exact le_of_eq (by ring)
  · rw [ite_eq_right he]
    split_ifs <;> positivity

end Collatz.Barrier.Strong
