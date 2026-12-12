import Collatz.CarryOutput

/-! # The pointwise and upper segment inequalities -/

namespace Collatz.Carry.Link
noncomputable section

variable {q L r i k m : ℕ} [NeZero q] {s t : Stage} (l : Link q r s t)

def score (m k i : ℕ) :=
  (s.base q r).expct fun u => (l.window m i k u).info q * s.early q r k u

theorem score_bound (m k i : ℕ) : l.score m k i ∈ Set.Icc (0:ℝ) 1 := by
  apply Law.bounded
  intro u
  obtain ⟨h,h'⟩ := (l.window m i k u).info_bound (q := q)
  obtain ⟨g,g'⟩ := s.early_bound q r k u
  exact ⟨mul_nonneg h g,(mul_le_of_le_one_right h g').trans h'⟩

theorem score_upper (hq : q = 3^L) {n : ℕ} (hi : i < n) (hm : r+i+(k+1) ≤ m)
    {η : ℝ} (hη : 0 < η) :
    l.score m k i ≤ η + 2*((q^(k+1):ℕ):ℝ)^4 / η * (s.E q (r+i) (k+1) - t.E q i (k+1)) +
      (s.V q r (n+k) - s.V q (r+i+1) k) := by
  let C := 2*((q^(k+1):ℕ):ℝ)^4 / η
  have hN : q^(k+1) = 3^(L*(k+1)) := by rw [hq,pow_mul]
  have hu : l.score m k i ≤ (s.base q r).expct fun u =>
      η + C * ((l.window m i k u).input - (l.window m i k u).output) +
        (s.early q r (n+k) u - (l.window m i k u).late q k) := by
    apply Law.mono_pos
    intro u h
    exact (l.window m i k u).weighted hN hq (dvd_refl _) _ hη
      (early := s.early q r k u) (value_mono _ (Nat.le_add_left _ _) _ _)
      (l.late_le m i k n hi h)
  rw [Law.add, Law.add, Law.const, Law.scale, Law.sub, Law.sub, l.input_expct,
      s.early_expct, l.late_expct] at hu
  exact hu.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (l.output_le hq hm) _) (by unfold C; positivity))) le_rfl)

end
end Collatz.Carry.Link
