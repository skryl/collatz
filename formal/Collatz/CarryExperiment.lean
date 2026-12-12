import Collatz.CarryBlend

/-!
# Iterating the adaptive draw and charging a block

The stage observes the ordered summaries. Its integer coordinate is
the hidden carry. A public binary exponent and integer numerator
encode the ternary congruence available at this date.
-/

namespace Collatz.Carry.Adaptive
noncomputable section
open Finset

structure Frame where
  base : Stage
  paid : base.O → ℕ
  publicNum : base.O → ℤ

def initial : Frame where
  base := {
    Ω := Unit
    O := Unit
    law := ⟨fun _ => 1,by simp, by simp⟩
    obs := id
    z := fun _ => 0 }
  paid _ := 0
  publicNum _ := 1

namespace Setup
variable (g : Setup)

def belief (s : Stage) (o : s.O) : Law g.Digit :=
  (s.law.post s.obs o).push fun x => (s.z x : g.Digit)

theorem dev_belief (s : Stage) (o : s.O) :
    g.dev (g.belief s o) =
      2 * bias (fun x => (s.z x : g.Digit)) (s.law.post s.obs o).p := by
  unfold dev belief bias
  rw [(s.law.post s.obs o).total, ZMod.card,mul_div_cancel₀ _ (by norm_num)]
  rfl

def nextZ (x : ℤ) (a : g.Draw) : ℤ :=
  (2^(g.expense (g.showDraw x a))*x + g.noise x a +
    g.correction (g.showDraw x a)) / (g.q : ℤ)

theorem nextZ_mul (x : ℤ) (a : g.Draw) :
    (g.q : ℤ) * g.nextZ x a =
      2^(g.expense (g.showDraw x a))*x + g.noise x a +
        g.correction (g.showDraw x a) :=
  Int.mul_ediv_cancel' (g.divides x a)

def next (s : Stage) : Stage where
  Ω := s.Ω × g.Draw
  O := s.O × g.Record
  law := joint s.law (fun x => g.blend (g.belief s (s.obs x)))
  obs xa := (s.obs xa.1, g.showDraw (s.z xa.1) xa.2)
  z xa := g.nextZ (s.z xa.1) xa.2

def experiment (s : Stage) :
    Route.Next g.q g.depth g.theta s (g.next s) where
  route := {
    A := g.Draw
    S := g.Record
    law := fun o _ => g.blend (g.belief s o)
    announce := fun _ x => g.showDraw x
    output := Prod.mk
    power := g.expense
    shift := g.correction
    noise := fun _ x => g.noise x
    dest := fun _ => g.nextZ
    exactStep := fun _ x a => by rw [pow_one]; exact g.nextZ_mul x a
    low := by
      intro o x y h
      rw [pow_one,← ZMod.intCast_eq_intCast_iff_dvd_sub] at h
      rw [h]
      simp
    unique := fun _ x => g.unique x
    small := by
      intro _ x a
      rw [mul_one]
      have hx := g.size_noise x a
      exact lt_of_lt_of_le (lt_add_of_pos_left _ (by positivity)) hx
    major := fun o => ⟨_,g.envelope_nonneg (g.belief s o),
      fun x a => (g.envelope_exact _ x a).le,by rw [pow_one]; exact g.total_envelope _⟩
    step := fun f => expct_joint s.law (fun x => g.blend (g.belief s (s.obs x)))
      (fun xa => f (s.obs xa.1, g.showDraw (s.z xa.1) xa.2) (g.nextZ (s.z xa.1) xa.2)) }
  recover := fun _ x y => g.recover x y
  scale := fun _ x => g.size_noise x

def advance (n : ℕ) (d : Frame) : Frame where
  base := g.next d.base
  paid p := d.paid p.1 + g.expense p.2
  publicNum p := 2^(g.expense p.2) *
    (d.publicNum p.1 + (3:ℤ)^(n+1) * (g.digit p.2).val)

def process : ℕ → Frame
  | 0 => initial
  | j+1 => g.advance (j*g.L) (process j)

def stages (_ : Unit) (j : ℕ) : Stage := (g.process j).base

theorem runs : Runs g.stages g.q g.depth 1 g.theta :=
  Route.runs (fun j => (g.process j).base) g.qcop g.depth_pos g.theta_pos.le
    (fun j => ⟨g.experiment (g.process j).base⟩)

def pay (d : Frame) := d.base.law.expct fun x => (d.paid (d.base.obs x) : ℝ)

def tax : ℝ := (g.B:ℝ)*g.q*2

theorem tax_pos : 0 < g.tax := by
  have hb : 0 < g.B := by unfold B; omega
  have hq := g.qpos
  unfold tax
  positivity

theorem pay_advance (d : Frame) (n : ℕ) :
    pay (g.advance n d) ≤ pay d + g.A + g.tax * first g.q d.base := by
  let wage (x : d.base.Ω) := g.blend (g.belief d.base (d.base.obs x))
  let biasAt (o : d.base.O) := bias
    (fun x => (d.base.z x : g.Digit)) (d.base.law.post d.base.obs o).p
  change (joint d.base.law wage).expct
    (fun xa => ((d.paid (d.base.obs xa.1) +
      g.expense (g.showDraw (d.base.z xa.1) xa.2) : ℕ) : ℝ)) ≤ _
  rw [expct_joint]
  have hf : first g.q d.base =
      d.base.law.expct (fun x => biasAt (d.base.obs x)) :=
    d.base.law.expct_push d.base.obs biasAt
  rw [hf, ← d.base.law.scale,pay,← d.base.law.const (g.A : ℝ),
    ← d.base.law.add, ← d.base.law.add]
  refine d.base.law.mono fun x => ?_
  simp only [Nat.cast_add,Law.add,Law.const]
  have h := g.cost_le (g.belief d.base (d.base.obs x)) (d.base.z x)
  rw [g.dev_belief] at h
  dsimp only [wage,tax,biasAt]
  linarith only [h]

theorem pay_process (k : ℕ) :
    pay (g.process k) ≤ (k:ℝ)*g.A +
      g.tax * ∑ j ∈ range k, first g.q (g.process j).base := by
  induction k with
  | zero => simp [pay,process,initial, Law.expct]
  | succ k ih =>
    rw [process, sum_range_succ,Nat.cast_succ]
    linarith only [ih,g.pay_advance (g.process k) (k*g.L)]

theorem next_digit (s : Stage) (o : s.O) (d : g.Digit) :
    ((s.law.post s.obs o).expct fun x =>
      (g.blend (g.belief s o)).expct fun a =>
        if g.digit (g.showDraw (s.z x) a) = d then 1 else 0) = 1 / (g.q : ℝ) := by
  let f (v : g.Digit) := (g.blend (g.belief s o)).expct fun a =>
    if g.digit (g.showDraw v a) = d then 1 else 0
  exact ((s.law.post s.obs o).expct_push (fun x => (s.z x : g.Digit)) f).symm.trans
    (g.digit_fair (g.belief s o) d)

end Setup
end
end Collatz.Carry.Adaptive
