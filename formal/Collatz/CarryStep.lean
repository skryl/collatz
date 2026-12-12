import Collatz.CarryLaw
import Collatz.CarryAffine
import Collatz.CarryAverage

/-! # Conditional digit windows and the finite segment estimate -/

namespace Collatz.Carry

open Finset
noncomputable section

/-- On one cell of the early information, the lower source digits and
the noise summary with lower noise digits are independently distributed.
Each decides a probability vector for the corresponding upper window. -/
structure Window (N : ℕ) [NeZero N] where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  src : Law X
  noise : Law Y
  p : X → Law (ZMod N)
  s : Y → Law (ZMod N)

namespace Window
attribute [instance] Window.fx Window.fy

variable {N q : ℕ} [NeZero N] [NeZero q] (w : Window N)

def late (q k : ℕ) [NeZero q] : ℝ := w.src.expct fun x => later (digit q) k 0 (w.p x).p

def info (q : ℕ) [NeZero q] : ℝ :=
  w.noise.expct fun y => uncertainty (digit q 0) (w.s y).p

def input : ℝ := w.src.expct fun x => sqMass (w.p x).p

def output : ℝ := w.src.expct fun x =>
    w.noise.expct fun y => sqMass (conv (w.p x).p (w.s y).p)

theorem info_bound : w.info q ∈ Set.Icc (0:ℝ) 1 :=
  w.noise.bounded fun y => uncertainty_bound _ _ (w.s y).nonneg (w.s y).total

theorem gain {L m k : ℕ} (hN : N = 3^m) (hq : q = 3^L) (hd : q^(k+1) ∣ N)
    (η : ℝ) (hη : 0 < η) :
    w.info q * w.late q k ≤ η + 2*(N:ℝ)^4 / η * (w.input - w.output) := by
  let C := 2*(N:ℝ)^4 / η
  have h (x : w.X) : w.info q * later (digit q) k 0 (w.p x).p ≤
      η+C*(sqMass (w.p x).p -
      w.noise.expct (fun y => sqMass (conv (w.p x).p (w.s y).p))) := by
    have ha := w.noise.mono fun y => digit_gain hN hq hd (w.p x).p (w.s y).p
      (w.s y).nonneg (w.s y).total η hη
    rw [Law.scale_right, Law.add, Law.const, Law.scale, Law.sub, Law.const] at ha
    exact ha
  have hb := w.src.mono h
  rw [Law.scale, Law.add, Law.const, Law.scale, Law.sub] at hb
  exact hb

theorem weighted {L m k : ℕ} (hN : N = 3^m) (hq : q = 3^L) (hd : q^(k+1) ∣ N)
    (η : ℝ) (hη : 0 < η) {early master : ℝ}
    (h₁ : early ≤ master) (h₂ : w.late q k ≤ master) :
    w.info q * early ≤ η + 2*(N:ℝ)^4 / η * (w.input - w.output) +
      (master - w.late q k) := by
  obtain ⟨hu,hu'⟩ := w.info_bound (q := q)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hu
  have h₄ := mul_le_of_le_one_left (sub_nonneg.mpr h₂) hu'
  linarith only [h₃,h₄,w.gain hN hq hd η hη]

end Window

end
end Collatz.Carry
