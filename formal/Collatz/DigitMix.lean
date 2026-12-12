import Collatz.DigitBias

/-!
# Averaging a block of ternary digits

Erase the highest remaining digit by averaging over its three values.
The difference before and after this operation is a centered test.
Iterating gives a comparison with the uniform average over all shifts
of the specified block, without changing any digit below it.
-/

namespace Collatz.Digit

open Finset

private noncomputable def eraseDigit (H : ℕ → ℝ) (h z : ℕ) : ℝ :=
  (H z + H (z + 3^h) + H (z + 2*3^h)) / 3

private theorem erase_range {H : ℕ → ℝ} (hr : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (h z : ℕ) :
    eraseDigit H h z ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ := hr z
  have h₁ := hr (z + 3^h)
  have h₂ := hr (z + 2 * 3^h)
  unfold eraseDigit
  constructor
  · linarith only [h₀.1, h₁.1, h₂.1]
  · linarith only [h₀.2, h₁.2, h₂.2]

private theorem erase_period {H : ℕ → ℝ} {h : ℕ} (hp : ∀ z, H (z+3^(h+1)) = H z) (z : ℕ) :
    eraseDigit H h (z + 3^h) = eraseDigit H h z := by
  unfold eraseDigit
  rw [show z + 3^h + 3^h = z + 2*3^h by ring,
    show z + 3^h + 2*3^h = z + 3^(h+1) by rw [pow_succ]; ring, hp]
  ring

/-- Erasing one digit changes the slice by at most the bias at that
digit. The argument permits an arbitrary fixed shift. -/
private theorem slice_erase (t p j d : ℕ) (H : ℕ → ℝ)
    (hr : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (hp : ∀ z, H (z+3^(p+j+1)) = H z) :
    |slice t p (fun z => H (z+d)) - slice t p (fun z => eraseDigit H (p+j) (z+d))| ≤
      bias t p j := by
  let F := fun z => H (z+d) - eraseDigit H (p+j) (z+d)
  have hb : ∀ z, |F z| ≤ 1 := by
    intro z
    have h₀ := hr (z+d)
    have h₁ := erase_range hr (p+j) (z+d)
    unfold F
    rw [abs_sub_le_iff]
    constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]
  have hq : ∀ z, F (z+3^(p+j+1)) = F z := by
    intro z
    unfold F
    rw [Nat.add_right_comm, hp, show z+d+3^(p+j+1) =
      z+d+3^(p+j)+3^(p+j)+3^(p+j) by rw [pow_succ]; ring]
    rw [erase_period hp, erase_period hp, erase_period hp]
  have hc : ∀ z, F z + F (z+3^(p+j)) + F (z+2*3^(p+j)) = 0 := by
    intro z
    unfold F
    rw [Nat.add_right_comm z _ d, Nat.add_right_comm z (2*_)]
    rw [show z+d+2*3^(p+j) = z+d+3^(p+j)+3^(p+j) by ring,
      erase_period hp, erase_period hp, erase_period hp]
    rw [show z+d+3^(p+j)+3^(p+j) = z+d+2*3^(p+j) by ring]
    unfold eraseDigit
    ring
  have he : slice t p (fun z => H (z+d)) - slice t p (fun z => eraseDigit H (p+j) (z+d)) =
      slice t p F := by
    unfold slice
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro w _
    by_cases h : ones t w = p <;> simp [h, F]
  rw [he]
  exact slice_le t p j ⟨F, hb, hq, hc⟩

private theorem erase_slice_eq (t p g c : ℕ) (H : ℕ → ℝ) :
    slice t p (fun z => eraseDigit H (p+g) (z+3^p*c)) =
      (slice t p (fun z => H (z+3^p*c)) +
       slice t p (fun z => H (z+3^p*(3^g+c))) +
       slice t p (fun z => H (z+3^p*(3^g+3^g+c)))) / 3 := by
  unfold slice
  rw [← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter, ← add_div, ← add_div,
    ← sum_add_distrib, ← sum_add_distrib, div_right_comm _ ((2:ℝ)^t) 3, sum_div _ _ (3:ℝ)]
  congr 1
  apply sum_congr rfl
  intro w _
  unfold eraseDigit
  rw [pow_add]
  ring_nf

/-- Splitting a uniform shift into three consecutive ranges erases
the top digit and leaves all the lower shifts equally weighted. -/
private theorem average_erase (t p g : ℕ) (H : ℕ → ℝ) :
    (∑ c ∈ range (3^g), slice t p (fun z => eraseDigit H (p+g) (z+3^p*c))) / 3^g =
    (∑ c ∈ range (3^(g+1)), slice t p (fun z => H (z+3^p*c))) / 3^(g+1) := by
  simp only [erase_slice_eq]
  rw [← sum_div, sum_add_distrib, sum_add_distrib,
    show (3:ℕ)^(g+1) = 3^g + 3^g + 3^g by rw [pow_succ]; ring,
    sum_range_add, sum_range_add _ (3^g) (3^g), pow_succ' (3:ℝ), div_div]

/-- For a fixed initial shift of the block, the discrepancy from a
uniform shift is bounded by the sum of its digit biases. -/
theorem slice_mix (t p g b : ℕ) (H : ℕ → ℝ)
    (hr : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (hp : ∀ z, H (z+3^(p+g)) = H z) :
    |slice t p (fun z => H (z+3^p*b)) -
      (∑ c ∈ range (3^g), slice t p (fun z => H (z+3^p*c))) / 3^g| ≤
      ∑ j ∈ range g, bias t p j := by
  induction g generalizing H with
  | zero =>
    simp only [Nat.add_zero] at hp
    have hs : (fun z => H (z+3^p*b)) = H := by
      funext z
      induction b with
      | zero => simp
      | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
    simp [hs]
  | succ g ih =>
    rw [← Nat.add_assoc] at hp
    rw [← average_erase, sum_range_succ, add_comm _ (bias t p g)]
    exact (abs_sub_le _ _ _).trans (add_le_add (slice_erase t p g (3^p*b) H hr hp)
      (ih (eraseDigit H (p+g)) (erase_range hr _) (erase_period hp)))

end Collatz.Digit
