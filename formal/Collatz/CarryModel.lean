import Collatz.CarryLaw
import Collatz.CarryAverage
import Mathlib.Data.ZMod.Basic

namespace Collatz.Carry
noncomputable section

structure Stage where
  Ω : Type
  O : Type
  [states : Fintype Ω]
  [observations : Fintype O]
  [obsEq : DecidableEq O]
  law : Law Ω
  obs : Ω → O
  z : Ω → ℤ

attribute [instance] Stage.states Stage.observations Stage.obsEq

/-- Conditional future draws at one observation and one low residue.
The output public record, multiplier exponent and additive correction
are fixed by the summary. The noise is an integer numerator. -/
structure Packet (O : Type) where
  A : Type
  S : Type
  [choices : Fintype A]
  [summaries : Fintype S]
  law : Law A
  summary : A → S
  output : S → O
  power : S → ℕ
  shift : S → ℤ
  noise : A → ℤ

attribute [instance] Packet.choices Packet.summaries

namespace Packet

variable {O : Type} (p : Packet O)

def num (x : ℤ) (a : p.A) :=
  2 ^ (p.power (p.summary a)) * x + p.noise a + p.shift (p.summary a)

def Good (q c r : ℕ) (θ : ℝ) : Prop :=
  (∀ a b, 0 < p.law.p a → 0 < p.law.p b → p.summary a = p.summary b →
     p.noise a = p.noise b → a = b) ∧
  (∀ a, 0 < p.law.p a → 2 * |p.noise a| < (q : ℤ)^(c*r)) ∧
  ∃ w : p.S → ℝ, (∀ s, 0 ≤ w s) ∧ (∀ a, p.law.p a ≤ w (p.summary a)) ∧
      ∑ s, w s ≤ θ^r

end Packet

def Stage.low (t : Stage) (q r : ℕ) (x : t.Ω) : ZMod (q^r) := ↑(t.z x)

structure Link (q r : ℕ) (s t : Stage) where
  draw : s.O → ZMod (q^r) → Packet t.O
  divisible : ∀ x : s.Ω, 0 < s.law.p x →
    let p := draw (s.obs x) (s.low q r x)
    ∀ a : p.A, 0 < p.law.p a → (q : ℤ)^r ∣ p.num (s.z x) a
  step : ∀ f : t.O → ℤ → ℝ,
    t.law.expct (fun y => f (t.obs y) (t.z y)) =
      s.law.expct fun x =>
        let p := draw (s.obs x) (s.low q r x)
        p.law.expct fun a =>
          f (p.output (p.summary a)) (p.num (s.z x) a / (q : ℤ)^r)

def Runs {ι : Type*} (T : ι → ℕ → Stage) (q c R : ℕ) (θ : ℝ) : Prop :=
  ∀ i j r, 0 < r → ∃ L : Link q r (T i j) (T i (j+r)),
    R ≤ r → ∀ x : (T i j).Ω, 0 < (T i j).law.p x →
      (L.draw ((T i j).obs x) ((T i j).low q r x)).Good q c r θ

def first (q : ℕ) [NeZero q] (s : Stage) : ℝ :=
  (s.law.push s.obs).expct fun o =>
    bias (fun x => (↑(s.z x) : ZMod q)) (s.law.post s.obs o).p

end
end Collatz.Carry
