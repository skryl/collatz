import Collatz.WeightedTail
import Collatz.RateCriterion

/-!
# Invariant colors force divergence of the weighted boundary sum

The argument allows a predicate P that differs from the invariant
color S only near its changes. Each finite run of comparisons has a
single denominator. Its initial scale is chosen after that denominator
is fixed. A uniform loss bound on finitely many possible initial
prefixes avoids any interchange of infinite choices.
-/
namespace Collatz

private theorem loss_uniform {P : Nat → Prop} {e : Nat}
    (h : ∀ N, ∃ L, ∀ X, L≤X → tally P 0 N * X ≤ e*loss P N X)
    (D : Nat) :
    ∃ T, ∀ n, n≤D → ∀ X, T≤X → tally P 0 (2^n) * X ≤ e*loss P (2^n) X := by
  induction D with
  | zero =>
    obtain ⟨T,hT⟩ := h (2^0)
    exact ⟨T,fun n hn => by rw [show n=0 by omega];exact hT⟩
  | succ D ih =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT⟩ := h (2^(D+1))
    refine ⟨S+T,fun n hn X hx => ?_⟩
    by_cases he : n=D+1
    · rw [he];exact hT _ (by omega)
    · exact hS n (by omega) X (by omega)

theorem loss_lower {P : Nat → Prop} (hp : CellDensity P)
    (hg : RelativeCells (fun n => ¬ P n)) :
    ∃ B R, ∀ D, ∃ T, ∀ n, R≤n → n≤D → ∀ X, T≤X → 0<X →
      2^n*X < B*loss P (2^n) X := by
  obtain ⟨d,_,hd⟩ := hp
  obtain ⟨R,hR⟩ := hd 0
  obtain ⟨e,he⟩ := hg.loss_floor
  refine ⟨d*e+1,R,fun D => ?_⟩
  obtain ⟨T,hT⟩ := loss_uniform he D
  refine ⟨T,fun n hn hn' X hx hx' => ?_⟩
  have hh := hR n hn
  rw [Nat.mul_zero] at hh
  have h₁ := Nat.le_trans (Nat.mul_le_mul_right X hh)
    (by rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.mul_le_mul_left _ (hT n hn' X hx) :
      d*tally P 0 (2^n)*X ≤ d*e*loss P (2^n) X)
  have h₂ := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos n) hx') h₁
  have := Nat.pos_of_mul_pos_left h₂
  rw [Nat.succ_mul]
  omega

theorem AtScale.large {F : Nat → Prop} {b M Y : Nat} (h : AtScale F M b 40 Y) :
    b≤Y := by
  obtain ⟨z,hw,hl,_⟩ := h
  have h₁ : b<2^b := Nat.lt_two_pow_self
  have h₂ := Nat.le_mul_of_pos_left (2^b) (Nat.two_pow_pos b)
  have h₃ := hw.low
  exact Nat.le_trans (by omega : b≤z) (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hl)

private theorem tiny_loss {b d X B A M : Nat}
    (h : B*A*d≤2^M) (g : 2^M*b≤A*d*X) : B*b≤X := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos M)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ g)
    (by rw [← Nat.mul_assoc,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h)

theorem CopiedColor.weighted_obstruction {S P E : Nat → Prop} (hc : CopiedColor S P E)
    (h : LowerDensity S) (g : LowerDensity (fun n => ¬ S n)) :
    ¬ WeightedFinite E := by
  intro he
  have h₁ : CellDensity P := (hc.inv.cells h).transfer
    ((sparse_switches hc.inv).subset (fun n e hf => e.2 (hc.pair n e.1 (hf.mp e.1))))
  have h₂ : RelativeCells (fun n => ¬ P n) :=
    (hc.inv.compl.relative_cells g).mono (fun n hn e => hn (hc.inner n e))
  obtain ⟨B,R,hB⟩ := loss_lower h₁ h₂
  obtain ⟨D,hD⟩ := switches_bound
  obtain ⟨L,hL⟩ := he.cost (B*(24*moveFactor D))
  let b := R+L+128
  have hb : 128≤b := by unfold b;omega
  obtain ⟨T,hT⟩ := hB (41*(2^b*2^b))
  let M := ceilingAt (b+T)
  obtain ⟨n,hw⟩ := choose_scale (Fault P E) M hb (Nat.le_refl 40) (by decide)
  have hN : AtScale (Fault P E) M b 40 (2^n) :=
    ⟨n,hw,Nat.le_refl _,Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hn : R≤n ∧ n≤41*(2^b*2^b) := by
    have := hw.low
    have := hw.high
    have := Nat.le_mul_of_pos_left (2^b) (Nat.two_pow_pos b)
    have : b<2^b := Nat.lt_two_pow_self
    have : R≤b := by unfold b;omega
    omega
  obtain ⟨X,hx,hX⟩ := hN.iterate hc hb (hD S hc.inv) T (Nat.le_refl M)
  have hs := hL b (by unfold b;omega) T M (Nat.le_refl M)
  have h₃ := hT n hn.1 hn.2 X (Nat.le_trans (Nat.le_add_left _ _) hx.large) hx.pos
  rw [Nat.mul_assoc (24*moveFactor D*_)] at hX
  exact Nat.not_lt_of_ge (tiny_loss hs hX) h₃

end Collatz
