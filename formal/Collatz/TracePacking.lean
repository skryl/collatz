import Collatz.Parity

/-!
# Packing distinct shortcut endpoints from a binary octave

The first `n` parity digits occur at most once each as complete words on
the octave `[2^n, 2^(n+1))`. Count small distinct endpoints directly and
bound the rest with a weighted sum over all binary words.
-/

namespace Collatz.Trace

open Finset

private theorem halve_lower (n x : ℕ) : x ≤ 2 ^ n * shortcut^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : x ≤ 2 * shortcut x := by unfold shortcut; split <;> omega
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left 2 (ih _))

/-- An odd start at least `2^n` cannot reach the shortcut cycle `{1,2}`
in its first `n` steps. -/
theorem odd_high (n x : ℕ) (hn : 0 < n) (hx : 2 ^ n ≤ x) (ho : x % 2 = 1) :
    2 < shortcut^[n] x := by
  cases n with
  | zero => omega
  | succ n =>
    have h : 2 * shortcut x = 3 * x + 1 := by simp [shortcut, ho]; omega
    rw [pow_succ] at hx
    rw [Function.iterate_succ_apply]
    by_contra! hl
    have := (halve_lower n (shortcut x)).trans (Nat.mul_le_mul_left _ hl)
    omega

/-! ## Endpoint and parity bounds -/

/-- Keep the intercept by enlarging the initial point by `2^n`. -/
private theorem endpoint_scaled (n x : ℕ) :
    2 ^ n * shortcut^[n] x ≤ 3 ^ oddInputs n x * (x + 2 ^ n) := by
  induction n generalizing x with
  | zero => simp [oddInputs]
  | succ n ih =>
    have he : 2 * (shortcut x + 2 ^ n) ≤ 3 ^ (x % 2) * (x + 2 ^ (n + 1)) := by
      have := Nat.two_pow_pos n
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, shortcut, pow_succ] <;> omega
    rw [Function.iterate_succ_apply, oddInputs, pow_add (3 : ℕ), pow_succ' (2 : ℕ),
      Nat.mul_assoc]
    apply (Nat.mul_le_mul_left 2 (ih (shortcut x))).trans
    rw [Nat.mul_left_comm, Nat.mul_assoc (3 ^ oddInputs n (shortcut x))]
    rw [pow_succ'] at he
    exact Nat.mul_le_mul_left _ he

private theorem endpoint_octave {n x : ℕ} (hx : x < 2 ^ (n + 1)) :
    shortcut^[n] x ≤ 3 * 3 ^ oddInputs n x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  apply (endpoint_scaled n x).trans
  rw [show 2 ^ n * (3 * 3 ^ oddInputs n x) =
    3 ^ oddInputs n x * (3 * 2 ^ n) by ac_rfl]
  rw [pow_succ] at hx
  exact Nat.mul_le_mul_left _ (by omega)

/-- Within any one period, a product weight on the first `n` parities
sums to at most the corresponding product over all binary words. -/
theorem interval_parity_sum (n s : ℕ) (A : Finset ℕ)
    (hr : ∀ x ∈ A, s ≤ x ∧ x < s + 2 ^ n) (a : ℝ) (ha : 0 ≤ a) :
    (∑ x ∈ A, a ^ oddInputs n x) ≤ (1 + a) ^ n := by
  have hi : Set.InjOn (parityWord n) (A : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := hr x hx
    obtain ⟨hy₁, hy₂⟩ := hr y hy
    apply (modEq_of_parityWord_eq he).eq_of_abs_lt
    rw [abs_lt]
    omega
  let w (p : Fin n → Fin 2) := ∏ i, a ^ (p i).val
  calc
    (∑ x ∈ A, a ^ oddInputs n x) = ∑ p ∈ A.image (parityWord n), w p := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro x _
      rw [oddInputs_eq_sum_parityWord, ← prod_pow_eq_pow_sum]
    _ ≤ ∑ p, w p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold w; positivity)
    _ = (1 + a) ^ n := by
      unfold w
      rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) => a ^ b.val)]
      simp [Fin.sum_univ_two]

theorem octave_parity_sum (n : ℕ) (A : Finset ℕ)
    (hr : ∀ x ∈ A, 2 ^ n ≤ x ∧ x < 2 ^ (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    (∑ x ∈ A, a ^ oddInputs n x) ≤ (1 + a) ^ n := by
  apply interval_parity_sum n (2 ^ n) A _ a ha
  simpa only [pow_succ, Nat.mul_two] using hr

private theorem blocks_parity_sum (n m : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ x ∈ range (2 ^ n * m), a ^ oddInputs n x) ≤ m * (1 + a) ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.cast_succ, add_mul, one_mul]
    apply add_le_add ih
    have hp (x : ℕ) : oddInputs n (2 ^ n * m + x) = oddInputs n x := by
      rw [Nat.add_comm, oddInputs_lift]
    simp only [hp]
    exact interval_parity_sum n 0 _ (by simp) a ha

/-! ## Packing by output size -/

/-- Below the threshold `(b^n)^2`, count positive outputs using injectivity.
Above it, charge each start against its parity weight `a^q`, with `a^2 ≥ 3`. -/
theorem octave_pack_bound (n : ℕ) (A : Finset ℕ)
    (hr : ∀ x ∈ A, 2 ^ n ≤ x ∧ x < 2 ^ (n + 1))
    (hi : Set.InjOn (shortcut^[n]) (A : Set ℕ))
    (a b : ℝ) (ha : 0 ≤ a) (ha' : 3 ≤ a ^ 2) (hb : 0 < b) :
    (A.card : ℝ) ≤ (b ^ 2) ^ n + 2 * ((1 + a) / b) ^ n := by
  let low (x : ℕ) : Prop := (shortcut^[n] x : ℝ) ≤ (b ^ n) ^ 2
  classical
  let L := A.filter low
  let H := A.filter fun x => ¬ low x
  have hL : (L.card : ℝ) ≤ (b ^ 2) ^ n := by
    let I := Icc 1 ⌊(b ^ n) ^ 2⌋₊
    have hl : L.card ≤ I.card := by
      apply card_le_card_of_injOn (shortcut^[n])
      · intro x hx
        obtain ⟨hx, hs⟩ := mem_filter.mp hx
        have hp : 0 < x := lt_of_lt_of_le (Nat.two_pow_pos _) (hr x hx).1
        have hh : 0 < shortcut^[n] x := by
          by_contra! h
          have he := halve_lower n x
          rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at he
          omega
        exact mem_Icc.mpr ⟨hh, Nat.le_floor hs⟩
      · exact hi.mono (filter_subset low A)
    have hc : I.card = ⌊(b ^ n) ^ 2⌋₊ := by simp [I]
    rw [hc] at hl
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
    exact (Nat.cast_le.mpr hl).trans (Nat.floor_le (by positivity))
  have hH : (H.card : ℝ) ≤ 2 * ((1 + a) / b) ^ n := by
    have hw (x : ℕ) (hx : x ∈ H) : b ^ n ≤ 2 * a ^ oddInputs n x := by
      obtain ⟨hx, hs⟩ := mem_filter.mp hx
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      have h₁ : (b ^ n) ^ 2 < shortcut^[n] x := lt_of_not_ge hs
      have h₂ : (shortcut^[n] x : ℝ) ≤ 3 * (3 : ℝ) ^ oddInputs n x :=
        by exact_mod_cast endpoint_octave (hr x hx).2
      rw [mul_pow, ← pow_mul a, Nat.mul_comm (oddInputs n x) 2, pow_mul a]
      exact (h₁.le.trans h₂).trans (mul_le_mul (by norm_num)
        (pow_le_pow_left₀ (by norm_num) ha' _) (by positivity) (by norm_num))
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < b ^ n)).mpr
    calc
      (H.card : ℝ) * b ^ n = ∑ _x ∈ H, b ^ n := by simp
      _ ≤ ∑ x ∈ H, 2 * a ^ oddInputs n x := sum_le_sum hw
      _ = 2 * ∑ x ∈ H, a ^ oddInputs n x := (mul_sum _ _ _).symm
      _ ≤ 2 * (1 + a) ^ n := mul_le_mul_of_nonneg_left
        (octave_parity_sum n H (fun x hx => hr x (mem_filter.mp hx).1) a ha) (by norm_num)
  have hc : L.card + H.card = A.card := card_filter_add_card_filter_not low
  rw [← hc, Nat.cast_add]
  exact add_le_add hL hH

/-- The rational choices `a = 26/15`, `b = 7/5` make both exponential
bases at most `49/25`. -/
theorem octave_pack_strong (n : ℕ) (A : Finset ℕ)
    (hr : ∀ x ∈ A, 2 ^ n ≤ x ∧ x < 2 ^ (n + 1))
    (hi : Set.InjOn (shortcut^[n]) (A : Set ℕ)) :
    (A.card : ℝ) ≤ 3 * (49 / 25 : ℝ) ^ n := by
  have h := octave_pack_bound n A hr hi (26 / 15) (7 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hp : ((1 + 26 / 15) / (7 / 5) : ℝ) ^ n ≤ (49 / 25 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [show (7 / 5 : ℝ) ^ 2 = 49 / 25 by norm_num] at h
  linarith only [h, hp]

theorem octave_pack (n : ℕ) (A : Finset ℕ)
    (hr : ∀ x ∈ A, 2 ^ n ≤ x ∧ x < 2 ^ (n + 1))
    (hi : Set.InjOn (shortcut^[n]) (A : Set ℕ)) :
    (A.card : ℝ) ≤ 4 * (199 / 100 : ℝ) ^ n := by
  exact (octave_pack_strong n A hr hi).trans (mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num))

/-! ## Large outputs without injectivity -/

/-- An input below `2^(n+2)` with output at least `2^n` has large
parity weight. The input range consists of four full parity periods. -/
theorem shortcut_large_bound (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (ha' : 3 ≤ a ^ 2)
    (hb : 0 < b) (hb' : b ^ 2 ≤ 2) :
    (((range (2 ^ (n + 2))).filter (fun x => 2 ^ n ≤ shortcut^[n] x)).card : ℝ)
      ≤ 12 * ((1 + a) / b) ^ n := by
  let A := (range (2 ^ (n + 2))).filter fun x => 2 ^ n ≤ shortcut^[n] x
  have hw (x : ℕ) (hx : x ∈ A) : b ^ n ≤ 3 * a ^ oddInputs n x := by
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    have hi : x < 2 ^ n * 4 := by
      simpa only [pow_add, show (2 : ℕ) ^ 2 = 4 by decide] using mem_range.mp hx
    have hc : 2 ^ n ≤ 5 * 3 ^ oddInputs n x := by
      apply hy.trans
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
      apply (endpoint_scaled n x).trans
      rw [show 2 ^ n * (5 * 3 ^ oddInputs n x) =
        3 ^ oddInputs n x * (5 * 2 ^ n) by ac_rfl]
      exact Nat.mul_le_mul_left _ (by omega)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hr : (2 : ℝ) ^ n ≤ 5 * (3 : ℝ) ^ oddInputs n x := by exact_mod_cast hc
    rw [← pow_mul b, Nat.mul_comm n 2, pow_mul b, mul_pow, ← pow_mul a,
      Nat.mul_comm (oddInputs n x) 2, pow_mul a]
    exact ((pow_le_pow_left₀ (by positivity) hb' n).trans hr).trans
      (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) ha' _) (by positivity)
        (by norm_num))
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < b ^ n)).mpr
  calc
    (A.card : ℝ) * b ^ n = ∑ _x ∈ A, b ^ n := by simp
    _ ≤ ∑ x ∈ A, 3 * a ^ oddInputs n x := sum_le_sum hw
    _ = 3 * ∑ x ∈ A, a ^ oddInputs n x := (mul_sum _ _ _).symm
    _ ≤ 3 * ∑ x ∈ range (2 ^ (n + 2)), a ^ oddInputs n x :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)) (by norm_num)
    _ ≤ 12 * (1 + a) ^ n := by
      rw [pow_add]
      have h := blocks_parity_sum n 4 a ha
      norm_num at h ⊢
      linarith only [h]

theorem shortcut_large_card (n : ℕ) :
    (((range (2 ^ (n + 2))).filter (fun x => 2 ^ n ≤ shortcut^[n] x)).card : ℝ)
      ≤ 12 * (49 / 25 : ℝ) ^ n := by
  apply (shortcut_large_bound n (26 / 15) (7 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by norm_num)

end Collatz.Trace
