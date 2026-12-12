import Collatz.CarryModel
import Mathlib.Data.Int.ModEq

/-!
# Combining conditional draws in the adaptive block process

The current observation determines a bound on each summary probability.
The bound must work for all integer lifts at once. A local draw also
recovers the integer noise from its binary residue and its summary.
These two facts allow concatenation with no loss in the counting bound.
-/

namespace Collatz.Carry.Adaptive
noncomputable section
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

def joint (p : Law X) (w : X → Law Y) : Law (X × Y) where
  p a := p.p a.1 * (w a.1).p a.2
  nonneg a := mul_nonneg (p.nonneg _) ((w _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

theorem expct_joint (p : Law X) (w : X → Law Y) (f : X × Y → ℝ) :
    (joint p w).expct f = p.expct fun x => (w x).expct fun y => f (x,y) := by
  simp only [joint, Law.expct, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- A multi-step conditional experiment. The hidden input can be any integer. -/
structure Route (q r c : ℕ) (θ : ℝ) (s t : Stage) where
  A : Type
  S : Type
  [choices : Fintype A]
  [summaries : Fintype S]
  law : s.O → ℤ → Law A
  announce : s.O → ℤ → A → S
  output : s.O → S → t.O
  power : S → ℕ
  shift : S → ℤ
  noise : s.O → ℤ → A → ℤ
  dest : s.O → ℤ → A → ℤ
  exactStep : ∀ o x a, (q : ℤ)^r * dest o x a =
    2^(power (announce o x a)) * x + noise o x a + shift (announce o x a)
  low : ∀ o x y, (q : ℤ)^r ∣ y-x →
    law o x = law o y ∧ announce o x = announce o y ∧ noise o x = noise o y
  unique : ∀ o x a b, announce o x a = announce o x b → noise o x a = noise o x b → a = b
  small : ∀ o x a, 2 * |noise o x a| < (q : ℤ)^(c*r)
  major : ∀ o, ∃ w : S → ℝ, (∀ u, 0 ≤ w u) ∧
    (∀ x a, (law o x).p a ≤ w (announce o x a)) ∧ ∑ u, w u ≤ θ^r
  step : ∀ f : t.O → ℤ → ℝ,
    t.law.expct (fun y => f (t.obs y) (t.z y)) =
      s.law.expct fun x =>
        (law (s.obs x) (s.z x)).expct fun a =>
          f (output (s.obs x) (announce (s.obs x) (s.z x) a))
            (dest (s.obs x) (s.z x) a)

attribute [instance] Route.choices Route.summaries

namespace Route
variable {q r c : ℕ} {θ : ℝ} {s t u : Stage}

def empty (q c : ℕ) (θ : ℝ) (s : Stage) : Route q 0 c θ s s where
  A := Unit
  S := Unit
  law _ _ := ⟨fun _ => 1, by simp, by simp⟩
  announce _ _ _ := ()
  output o _ := o
  power _ := 0
  shift _ := 0
  noise _ _ _ := 0
  dest _ x _ := x
  exactStep := by simp
  low := by simp
  unique := by simp
  small := by simp
  major _ := ⟨fun _ => 1, by simp, by simp, by simp⟩
  step := by simp [Law.expct]

variable (p : Route q r c θ s t)

def packet (o : s.O) (x : ℤ) : Packet t.O where
  A := p.A
  S := p.S
  law := p.law o x
  summary := p.announce o x
  output := p.output o
  power := p.power
  shift := p.shift
  noise := p.noise o x

theorem packet_eq (o : s.O) (x y : ℤ) (h : (q : ℤ)^r ∣ y-x) :
    p.packet o x = p.packet o y := by
  obtain ⟨hl,ha,hn⟩ := p.low o x y h
  unfold packet
  rw [hl,ha,hn]

theorem packet_good (o : s.O) (x : ℤ) : (p.packet o x).Good q c r θ := by
  obtain ⟨w,hw,hle,hs⟩ := p.major o
  exact ⟨fun a b _ _ => p.unique o x a b, fun a _ => p.small o x a, w,hw,hle x,hs⟩

theorem packet_at [NeZero q] (o : s.O) (x : ℤ) :
    p.packet o ((x : ZMod (q^r)).val : ℤ) = p.packet o x := by
  apply p.packet_eq
  rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

def link [NeZero q] : Link q r s t where
  draw o d := p.packet o (d.val : ℤ)
  divisible := by
    intro x _
    dsimp only [Stage.low]
    rw [p.packet_at]
    intro a _
    exact ⟨p.dest _ _ a, (p.exactStep _ _ a).symm⟩
  step f := by
    rw [p.step]
    refine congrArg s.law.expct ?_
    funext x
    dsimp only [Stage.low]
    rw [p.packet_at]
    refine congrArg (p.law _ _).expct ?_
    funext a
    change _ = f _ ((2^_ * s.z x + _ + _) / (q : ℤ)^r)
    dsimp only [packet]
    rw [← p.exactStep, Int.mul_ediv_cancel_left _ (by have hq := Nat.pos_of_ne_zero (NeZero.ne q); positivity)]

/-- A one-step experiment in which the binary residue determines the noise. -/
structure Next (q c : ℕ) (θ : ℝ) (t u : Stage) where
  route : Route q 1 c θ t u
  recover : ∀ o x y a b, route.announce o x a = route.announce o y b →
    (2 : ℤ)^(route.power (route.announce o x a)) ∣
      route.noise o y b - route.noise o x a →
    route.noise o x a = route.noise o y b
  scale : ∀ o x a, (2 : ℤ)^(route.power (route.announce o x a)) +
      2 * |route.noise o x a| ≤ (q : ℤ)^c

def visible (o : s.O) (x : ℤ) (a : p.A) := p.output o (p.announce o x a)

theorem low_dest [NeZero q] (o : s.O) (x y : ℤ) (h : (q : ℤ)^(r+1) ∣ y-x) (a : p.A) :
    (q : ℤ)^1 ∣ p.dest o y a - p.dest o x a := by
  obtain ⟨_,ha,hn⟩ := p.low o x y ((pow_dvd_pow _ (Nat.le_succ r)).trans h)
  apply Int.dvd_of_mul_dvd_mul_left (a := (q : ℤ)^r) (by have hq := Nat.pos_of_ne_zero (NeZero.ne q); positivity)
  rw [mul_sub, p.exactStep, p.exactStep, ha,hn,add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub, ← mul_sub, ← pow_add]
  exact dvd_mul_of_dvd_right h _

private theorem cancel_noise {e : ℕ} {m m' z z' : ℤ}
    (hq : Nat.Coprime 2 q)
    (h : (2:ℤ)^e * m + (q:ℤ)^r * z = 2^e * m' + (q:ℤ)^r * z') :
    (2:ℤ)^e ∣ z'-z := by
  have hh : (2:ℤ)^e ∣ (q:ℤ)^r * (z'-z) := by
    refine ⟨m-m',?_⟩
    rw [mul_sub,mul_sub]
    omega
  rw [← Int.natAbs_dvd_natAbs] at hh ⊢
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hh
  rw [Int.natAbs_pow]
  exact (hq.pow e r).dvd_of_dvd_mul_left hh

private theorem small_append {e : ℕ} {m z : ℤ}
    (hq : 0 < q) (hc : 1 ≤ c)
    (hm : 2 * |m| < (q:ℤ)^(c*r))
    (hz : (2:ℤ)^e + 2 * |z| ≤ (q:ℤ)^c) :
    2 * |(2:ℤ)^e * m + (q:ℤ)^r * z| < (q:ℤ)^(c*(r+1)) := by
  have hr : (q:ℤ)^r ≤ (q:ℤ)^(c*r) :=
    pow_le_pow_right₀ (by exact_mod_cast hq) (Nat.le_mul_of_pos_left r hc)
  calc
    _ ≤ 2 * (|(2:ℤ)^e*m| + |(q:ℤ)^r*z|) := by
      gcongr
      exact abs_add_le _ _
    _ = 2^e * (2*|m|) + (q:ℤ)^r * (2*|z|) := by
      rw [abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<2^e by positivity),
        abs_of_pos (show (0:ℤ)<q^r by positivity)]
      ring
    _ < 2^e * (q:ℤ)^(c*r) + (q:ℤ)^(c*r) * (2*|z|) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hm (by positivity))
        (mul_le_mul_of_nonneg_right hr (by positivity))
    _ = ((2:ℤ)^e + 2 * |z|) * (q:ℤ)^(c*r) := by ring
    _ ≤ (q:ℤ)^c * (q:ℤ)^(c*r) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by rw [← pow_add, show c+c*r = c*(r+1) by ring]

def extend [NeZero q] (d : Next q c θ t u) (hq : Nat.Coprime 2 q) (hc : 1 ≤ c) (hθ : 0 ≤ θ) :
    Route q (r+1) c θ s u where
  A := p.A × d.route.A
  S := p.S × d.route.S
  law o x := joint (p.law o x) fun a =>
    d.route.law (p.visible o x a) (p.dest o x a)
  announce o x ab := (p.announce o x ab.1,
    d.route.announce (p.visible o x ab.1) (p.dest o x ab.1) ab.2)
  output o v := d.route.output (p.output o v.1) v.2
  power v := p.power v.1 + d.route.power v.2
  shift v := 2^(d.route.power v.2) * p.shift v.1 + (q : ℤ)^r * d.route.shift v.2
  noise o x ab :=
    let v := d.route.announce (p.visible o x ab.1) (p.dest o x ab.1) ab.2
    2^(d.route.power v) * p.noise o x ab.1 + (q : ℤ)^r *
      d.route.noise (p.visible o x ab.1) (p.dest o x ab.1) ab.2
  dest o x ab := d.route.dest (p.visible o x ab.1) (p.dest o x ab.1) ab.2
  exactStep := by
    intro o x ab
    have h := d.route.exactStep (p.visible o x ab.1) (p.dest o x ab.1) ab.2
    rw [pow_one] at h
    dsimp only
    rw [pow_succ, mul_assoc, h,pow_add]
    simp only [mul_add]
    rw [mul_left_comm ((q : ℤ)^r) (2^_), p.exactStep]
    ring
  low := by
    intro o x y h
    obtain ⟨hl,ha,hn⟩ := p.low o x y ((pow_dvd_pow _ (Nat.le_succ r)).trans h)
    have hv : p.visible o x = p.visible o y := by unfold visible; rw [ha]
    have he (a : p.A) :=
      d.route.low (p.visible o y a) (p.dest o x a) (p.dest o y a) (p.low_dest o x y h a)
    rw [hl,ha,hn,hv]
    refine ⟨?_,?_,?_⟩
    · exact congrArg (joint _) (funext fun a => (he a).1)
    · funext ab
      rw [(he ab.1).2.1]
    · funext ab
      dsimp only
      rw [(he ab.1).2.1,(he ab.1).2.2]
  unique := by
    rintro o x ⟨a,b⟩ ⟨a',b'⟩ hs hn
    dsimp only at hs hn
    obtain ⟨hs₁,hs₂⟩ := Prod.mk.inj hs
    have hv : p.visible o x a = p.visible o x a' := by unfold visible; rw [hs₁]
    rw [← hv] at hs₂ hn
    rw [← hs₂] at hn
    have hc := d.recover _ _ _ _ _ hs₂ (cancel_noise hq hn)
    rw [← hc] at hn
    have haa := p.unique o x a a' hs₁
      (mul_left_cancel₀ (by positivity) (add_right_cancel hn))
    subst a'
    have hbb := d.route.unique _ _ _ _ hs₂ hc
    subst b'
    rfl
  small := by
    intro o x ab
    exact small_append (Nat.pos_of_ne_zero (NeZero.ne q)) hc (p.small o x ab.1)
      (d.scale (p.visible o x ab.1) (p.dest o x ab.1) ab.2)
  major := by
    intro o
    obtain ⟨w,hw,hw',hwθ⟩ := p.major o
    choose v hv hv' hvθ using d.route.major
    refine ⟨fun ij => w ij.1 * v (p.output o ij.1) ij.2,
      fun ij => mul_nonneg (hw _) (hv _ _),?_,?_⟩
    · intro x ab
      exact mul_le_mul (hw' x ab.1)
        (hv' (p.visible o x ab.1) (p.dest o x ab.1) ab.2)
        ((d.route.law _ _).nonneg _) (hw _)
    · rw [Fintype.sum_prod_type,pow_succ]
      simp only [← mul_sum]
      apply le_trans _ (mul_le_mul_of_nonneg_right hwθ hθ)
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by simpa using hvθ (p.output o i)) (hw i)
  step f := by
    rw [d.route.step,p.step (fun o z => (d.route.law o z).expct fun a =>
      f (d.route.output o (d.route.announce o z a)) (d.route.dest o z a))]
    simp only [expct_joint,visible]

theorem runs [NeZero q] (T : ℕ → Stage)
    (hq : Nat.Coprime 2 q) (hc : 1 ≤ c) (hθ : 0 ≤ θ)
    (step : ∀ i, Nonempty (Next q c θ (T i) (T (i+1)))) :
    Runs (fun _ : Unit => T) q c 1 θ := by
  intro _ j r _
  have h (m : ℕ) : Nonempty (Route q m c θ (T j) (T (j+m))) := by
    induction m with
    | zero => exact ⟨empty q c θ (T j)⟩
    | succ m ih =>
      obtain ⟨route⟩ := ih
      obtain ⟨d⟩ := step (j+m)
      exact ⟨route.extend d hq hc hθ⟩
  obtain ⟨route⟩ := h r
  exact ⟨route.link, fun _ x _ => route.packet_good _ _⟩

end Route
end
end Collatz.Carry.Adaptive
