import Collatz.Delay

/-!
# Paying for one binary digit at every positive gap

At height bound H consider a concave function of k with successive
differences 24H - 4 totalCost(k). Its curvature pays at each move.
Subtract the maximum possible waiting charge, then add the actual
charge so that each hold also decreases the mean.
-/
namespace Collatz

noncomputable def altitude (H : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => altitude H k + (24*H - 4*totalCost k)

theorem altitude_le (H k : Nat) : altitude H k ≤ 24*H*k := by
  induction k with
  | zero => simp [altitude]
  | succ k ih =>
    rw [altitude,Nat.mul_succ]
    omega

theorem altitude_ge {H k : Nat} (hk : k≤H) : 8*H*k ≤ altitude H k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega)
    have := totalCost_le k
    rw [altitude,Nat.mul_succ]
    omega

theorem altitude_cost {H k : Nat} (hk : k≤H) :
    H*k + waitingCost k ≤ altitude H k := by
  have hh : k≤H*k := by
    by_cases h : H=0
    · omega
    · exact Nat.le_mul_of_pos_left _ (by omega)
  have := waitingCost_le k
  have h := altitude_ge hk
  rw [Nat.mul_assoc] at h
  omega

theorem altitude_move {H k : Nat} (hk : k+1≤H) :
    altitude H (k+2) + altitude H k + 4*waitingCost (k+1) = 2*altitude H (k+1) := by
  have := totalCost_le (k+1)
  rw [altitude,altitude]
  rw [totalCost] at *
  omega

noncomputable def Offset.height (H : Nat) (s : Offset) :=
  altitude H s.gap - waitingCost s.gap + s.delay

theorem Offset.height_le (H : Nat) (s : Offset) (hk : s.gap≤H) :
    s.height H ≤ altitude H s.gap := by
  have := s.delay_le
  have := altitude_cost hk
  unfold height
  omega

theorem Offset.height_ge {H : Nat} (s : Offset) (hk : s.gap≤H) :
    H*s.gap ≤ s.height H := by
  have := altitude_cost hk
  unfold height
  omega

theorem Offset.height_drop {H : Nat} (s : Offset) (hk : 0<s.gap) (hb : s.gap<H) :
    s.left.height H + s.right.height H + 2 ≤ 2*s.height H := by
  by_cases he : s.delta%2=0
  · have := s.holding hk he
    have hl : s.left.gap=s.gap := by simp [left,he]
    have hr : s.right.gap=s.gap := by simp [right,he]
    unfold height
    rw [hl,hr]
    omega
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.gap≠0)
    rw [← Nat.add_one] at hk'
    have hl : s.left.gap=k+2 := by simp [left,he,hk']
    have hr : s.right.gap=k := by simp [right,he,hk']
    have h₁ := s.left.height_le H (by omega)
    have h₂ := s.right.height_le H (by omega)
    rw [hl] at h₁
    rw [hr] at h₂
    have h₃ := altitude_move (H := H) (k := k) (by omega)
    have h₄ : 1≤waitingCost (k+1) := by simp [waitingCost]
    unfold height at h₁ h₂ ⊢
    rw [hk']
    omega

theorem Offset.height_zero {H : Nat} (hH : 0<H) (s : Offset) (hk : s.gap=0) :
    s.left.height H + s.right.height H ≤ 48*H := by
  have bound (u : Offset) (hu : u.gap≤1) : u.height H ≤ 24*H := by
    have h := altitude_le H u.gap
    have g := Nat.mul_le_mul_left (24*H) hu
    have := u.height_le H (by omega)
    omega
  have h₁ := bound s.left (by unfold left; split <;> simp [hk])
  have h₂ := bound s.right (by unfold right; split <;> simp [hk])
  omega

end Collatz
