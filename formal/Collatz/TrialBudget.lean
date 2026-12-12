import Collatz.LocalExit

/-!
# Summing the costs of descents and pauses
-/

namespace Collatz.Block

open Pair

/-- Combine the two resources that decrease along the successful trials.
A pause may cost a little span, and must then reduce the cardinality. -/
def work (P b g m : ℕ) : ℕ := g + 4*(b+P)*m

def duration (P b g m : ℕ) : ℕ := cost b g + 2048*b*(b+P)*m

theorem duration_le (P b g m : ℕ) :
    duration P b g m ≤ 512*b*(b+work P b g m) := by
  have := cost_le b g
  unfold duration work
  nlinarith [Nat.zero_le (b*g)]

theorem work_size {P b g m : ℕ} (hp : 0 < P) (h : work P b g m ≤ P^3) : m ≤ P^2 := by
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← pow_succ']
  apply le_trans _ h
  unfold work
  exact le_trans (Nat.mul_le_mul_right _ (show P ≤ 4*(b+P) by omega)) (Nat.le_add_left ..)

private theorem cost_log {P j : ℕ} (hp : 256 ≤ P) (hj : j ≤ P^3 + 4*P^2) :
    Nat.log 2 j ≤ 4*P := by
  have h₁ : P^2 ≤ P^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : 5*P^3 ≤ P^4 := by
    rw [pow_succ' P 3]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : j ≤ 2^(4*P) := by
    rw [Nat.mul_comm 4 P, pow_mul]
    exact (show j ≤ P^4 by omega).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  exact (Nat.log_mono_right h₃).trans (Nat.log_pow (by decide) _).le

theorem trial_time {P b g : ℕ} (hp : 256 ≤ P) (hb : b ≤ P^2) (hg : g ≤ P^3) :
    exitCost b (max b g) ≤ 684*b*(b+P) := by
  let G := max b g
  have hG : b ≤ G := le_max_left ..
  have ht := exitCost_add_cost_le hG
  have hd := cost_add_le b (G-b) b
  rw [Nat.sub_add_cancel hG] at hd
  have hl := cost_log hp (show G+b ≤ P^3 + 4*P^2 by unfold G; omega)
  have hu : exitCost b G ≤ 114*b*(b + Nat.log 2 (G+b) + 1) := by omega
  apply hu.trans
  rw [show 684*b*(b+P) = 114*b*(6*(b+P)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem trial_cap {P b g : ℕ} (hp : 256 ≤ P) (hb : b ≤ P^2) (hg : g ≤ P^3) :
    exitCost b (max b g) ≤ P^6 := by
  apply (trial_time hp hb hg).trans
  have h₁ : P ≤ P^2 := Nat.le_self_pow (by decide) _
  have h₂ : 1368 ≤ P^2 := by nlinarith
  calc
    _ ≤ 684*P^2*(2*P^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (by omega)
    _ = 1368*P^4 := by ring
    _ ≤ P^2*P^4 := Nat.mul_le_mul_right _ h₂
    _ = P^6 := by ring

/-- A successful descent without interruptions reduces the spread by b. -/
theorem descent_budget {P b g g' m : ℕ}
    (h : g' ≤ max b g - b) (hpos : 0 < g') :
    work P b g' m + b ≤ work P b g m ∧
    exitCost b (max b g) + duration P b g' m ≤ duration P b g m := by
  have hb : b ≤ g := by omega
  rw [max_eq_right hb] at h ⊢
  have h₁ := exitCost_add_cost_le hb
  have h₂ := cost_mono b h
  unfold work duration
  omega

/-- A tie can end a trial early. Charge its interval and a full pause
against the path lost in that pause. -/
theorem reset_budget {P b g g' m m' : ℕ}
    (hp : 256 ≤ P) (hb : 128 ≤ b) (hb' : b ≤ P^2) (hg : g ≤ P^3)
    (hm : m' < m) (h : g' ≤ max b g + b + P) :
    work P b g' m' + b ≤ work P b g m ∧
    exitCost b (max b g) + P + duration P b g' m' ≤ duration P b g m := by
  constructor
  · have := Nat.mul_le_mul_left (4*(b+P)) (show m'+1 ≤ m from hm)
    rw [Nat.mul_succ] at this
    unfold work
    omega
  have ht := trial_time hp hb' hg
  have h₁ : P ≤ P^2 := Nat.le_self_pow (by decide) _
  have hl := cost_log hp (show g+(2*b+P)+b ≤ P^3+4*P^2 by omega)
  have hd : cost b g' ≤ cost b g + 684*b*(b+P) := by
    apply le_trans (cost_mono b (show g' ≤ g+(2*b+P) by omega))
    apply (cost_add_le _ _ _).trans
    apply Nat.add_le_add_left
    rw [show 684*b*(b+P) = 114*b*(6*(b+P)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ := Nat.mul_le_mul_left (2048*b*(b+P)) (show m'+1 ≤ m from hm)
  rw [Nat.mul_succ] at h₂
  have h₃ : P ≤ b*(b+P) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  unfold duration
  linarith only [ht, hd, h₂, h₃, Nat.zero_le (b*(b+P))]

end Collatz.Block
