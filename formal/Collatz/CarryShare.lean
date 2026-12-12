import Collatz.CarryWitness

/-!
# Uniform ternary lifts and the expected block budget

The public congruence extends by one condition on the next public
digit. A pending last label makes the congruence certify all required
moves, so no final reserve round is necessary.
-/

namespace Collatz.Carry.Adaptive.Setup
noncomputable section
open Finset

variable (g : Setup)

private theorem cancel_binary (a k : ℕ) (v : ℤ) :
    ((3 : ℤ)^k ∣ 2^a * v) ↔ ((3 : ℤ)^k ∣ v) := by
  constructor
  · intro h
    rw [← Int.natAbs_dvd_natAbs] at h ⊢
    rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at h
    rw [Int.natAbs_pow]
    exact ((show Nat.Coprime 3 2 by decide).pow k a).dvd_of_dvd_mul_left h
  · intro h
    exact dvd_mul_of_dvd_right h _

private theorem digit_divides (n : ℕ) (v : ℤ) (d : g.Digit) :
    ((3:ℤ)^(n+g.L+1) ∣ v-3^(n+1)*(d.val:ℤ)) ↔
      ((3:ℤ)^(n+1) ∣ v) ∧ d = ((v/3^(n+1):ℤ) : g.Digit) := by
  rw [show n+g.L+1 = n+1+g.L by omega,pow_add]
  have he (h : (3:ℤ)^(n+1) ∣ v) :
      (3:ℤ)^(n+1)*3^g.L ∣ v-3^(n+1)*(d.val:ℤ) ↔
        d = ((v / 3^(n+1) : ℤ) : g.Digit) := by
    have hh := Int.mul_ediv_cancel' h
    rw [show v-3^(n+1)*(d.val:ℤ) = (3:ℤ)^(n+1) * (v / 3^(n+1) - d.val)
      by rw [mul_sub,hh]]
    have hd : ((d.val:ℤ) : g.Digit) = d := by simp
    have hi := ZMod.intCast_eq_intCast_iff_dvd_sub (d.val:ℤ) (v / 3^(n+1)) g.q
    rw [hd] at hi
    rw [hi, show (g.q:ℤ) = 3^g.L by simp [q]]
    exact ⟨fun h' => Int.dvd_of_mul_dvd_mul_left (by positivity) h',
      fun h' => mul_dvd_mul_left _ h'⟩
  constructor
  · intro h
    have hv : (3:ℤ)^(n+1) ∣ v := by
      have hsub := (dvd_mul_right _ _).trans h
      simpa using dvd_add hsub (dvd_mul_right ((3:ℤ)^(n+1)) (d.val:ℤ))
    exact ⟨hv,(he hv).mp h⟩
  · exact fun h => (he h.1).mpr h.2

theorem accept_advance (d : Frame) (n x : ℕ) (o : d.base.O) (s : g.Record) :
    accept (g.advance n d) (n+g.L) x (o,s) =
      accept d n x o *
        if g.digit s = ((gap d x o / 3^(n+1) : ℤ) : g.Digit) then 1 else 0 := by
  have hc : gap (g.advance n d) x (o,s) =
      2^(g.expense s)*(gap d x o - (3:ℤ)^(n+1)*(g.digit s).val) := by
    dsimp only [gap,advance]
    rw [show d.paid o + g.expense s + 1 = g.expense s + (d.paid o+1) by omega, pow_add]
    ring
  unfold accept
  simp only [hc,cancel_binary,g.digit_divides]
  split_ifs <;> norm_num <;> tauto

theorem share_advance (d : Frame) (n x : ℕ) :
    share (g.advance n d) (n+g.L) x = share d n x * (1/(g.q:ℝ)) := by
  let f (o : d.base.O) (i : d.base.Ω) :=
    (g.blend (g.belief d.base o)).expct fun a =>
      accept (g.advance n d) (n+g.L) x (o, g.showDraw (d.base.z i) a)
  have hf (o : d.base.O) : (d.base.law.post d.base.obs o).expct (f o) =
      accept d n x o * (1/(g.q:ℝ)) := by
    unfold f
    simp only [g.accept_advance,Law.scale]
    rw [g.next_digit]
  calc
    _ = d.base.law.expct (fun i => f (d.base.obs i) i) :=
      expct_joint d.base.law (fun i => g.blend (g.belief d.base (d.base.obs i)))
        (fun ia => accept (g.advance n d) (n+g.L) x
          (d.base.obs ia.1, g.showDraw (d.base.z ia.1) ia.2))
    _ = _ := by
      rw [← d.base.law.tower d.base.obs f]
      simp_rw [hf]
      rw [Law.scale_right,Law.expct_push]
      rfl

theorem share_process (j i : ℕ) :
    share (g.process j) (j*g.L) (3*i+2) = 1/(3:ℝ)^(j*g.L) := by
  induction j with
  | zero =>
    have h : (3:ℤ)^(0+1) ∣ gap initial (3*i+2) () := by
      dsimp [gap,initial]
      refine ⟨2*i+1,?_⟩
      ring
    simp only [process,zero_mul,share,Law.expct]
    change (∑ x : Unit, (1:ℝ) * accept initial 0 (3*i+2) x) = _
    rw [Fintype.sum_unique]
    change 1 * accept initial 0 (3*i+2) () = _
    simpa [accept] using h
  | succ j ih =>
    rw [process,Nat.succ_mul,g.share_advance,ih,pow_add]
    simp [q,mul_comm]

theorem total_bound (k : ℕ) :
    (∑ i ∈ range (3^(k*g.L)), (minCost (k*g.L) (3*i+2) : ℝ)) ≤
      (3:ℝ)^(k*g.L) * ((k:ℝ)*g.A + g.tax * ∑ j ∈ range k, first g.q (g.stages () j)) :=
  (cost_total (g.certified k) (g.share_process k)).trans
    (mul_le_mul_of_nonneg_left (g.pay_process k) (by positivity))

end
end Collatz.Carry.Adaptive.Setup
