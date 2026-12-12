import Collatz.Parity
import Collatz.AdditiveTriple

/-!
# Lifts of twisted shortcut frequencies

A frequency is represented by its point on the complex unit circle.
Thus multiplication by a natural number on the additive torus is
exponentiation. The intermediate lift in (2) is a function of the
common projected frequency, independent of its chosen binary lift.
-/

namespace Collatz.Mode
open Finset Function ComplexConjugate
noncomputable section

theorem coprime (j q : ℕ) : (2^j).Coprime (3^q) :=
  Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))

theorem affine_cover (j q a : ℕ) :
    ∀ y < 2^j, ∃ z < 2^j, (a + 3^q * z) % 2^j = y := by
  let f : Fin (2^j) → Fin (2^j) :=
    fun z => ⟨(a + 3^q*z.val) % 2^j, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hi : Injective f := by
    intro x y h
    have he : a + 3^q*x.val ≡ a + 3^q*y.val [MOD 2^j] := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (coprime j q)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) he)).eq_of_lt_of_lt x.isLt y.isLt)
  intro y hy
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hi ⟨y,hy⟩
  exact ⟨z.val, z.isLt, congrArg Fin.val hz⟩

private theorem inverse_exists (j q : ℕ) : ∃ a b : ℕ, 3^q*a = 1 + 2^j*b := by
  by_cases hj : j = 0
  · subst j
    exact ⟨1,3^q-1, by rw [mul_one, pow_zero, one_mul]; exact (Nat.add_sub_of_le (show 1 ≤ 3^q by exact Nat.one_le_pow _ _ (by decide))).symm⟩
  have hl : 1 < 2^j := one_lt_pow₀ (by decide) hj
  obtain ⟨a, _, ha⟩ := affine_cover j q 0 1 hl
  rw [zero_add] at ha
  exact ⟨a,3^q*a/2^j, by rw [← ha, Nat.mod_add_div]⟩

/-- The unit phase satisfying both equations at the cut, (2). -/
theorem compatible {j q : ℕ} {w u : ℂ} (_hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (he : w^(2^j) = u^(3^q)) :
    ∃! v : ℂ, v^(3^q) = w ∧ v^(2^j) = u := by
  obtain ⟨a, b, hab⟩ := inverse_exists j q
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨w^a / u^b, ⟨?_, ?_⟩, ?_⟩
  · rw [div_pow, pow_right_comm w a, ← pow_mul, hab, pow_add, pow_one,
      pow_mul, he, pow_right_comm u (3^q) b, mul_div_cancel_right₀ _ (by positivity)]
  · rw [div_pow, pow_right_comm w a, he, ← pow_mul, hab, pow_add, pow_one, pow_mul,
      pow_right_comm u (2^j) b, mul_div_cancel_right₀ _ (by positivity)]
  · rintro v ⟨hv, hu''⟩
    rw [← hv, ← hu'', ← pow_mul, hab, pow_add, pow_one, pow_mul, mul_div_cancel_right₀]
    rw [hu'']
    positivity

/-- Canonical solution at an admissible cut, and a default elsewhere. -/
def lift (j q r : ℕ) (t w : ℂ) : ℂ := by
  classical
  exact if h : ∃ v : ℂ, v^(3^q) = w ∧ v^(2^j) = t^(3^r) then h.choose else 1

theorem lift_spec {j q r : ℕ} {t w : ℂ} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (he : w^(2^j) = t^(3^(q+r))) :
    lift j q r t w ^ (3^q) = w ∧ lift j q r t w ^ (2^j) = t^(3^r) := by
  rw [Nat.add_comm q, pow_add, pow_mul] at he
  obtain h := (compatible hw (by rw [norm_pow, ht, one_pow]) he).exists
  rw [lift, dite_eq_left h]
  exact h.choose_spec

theorem norm_lift {j q r : ℕ} {t w : ℂ} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (he : w^(2^j) = t^(3^(q+r))) : ‖lift j q r t w‖ = 1 := by
  rw [← (lift_spec hw ht he).1, norm_pow] at hw
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (pow_lt_one₀ (norm_nonneg _) h (show (3:ℕ)^q ≠ 0 by positivity)).ne hw
  · exact (one_lt_pow₀ h (show (3:ℕ)^q ≠ 0 by positivity)).ne hw.symm

end
end Collatz.Mode
