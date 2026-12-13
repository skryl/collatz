import Collatz.GapZero

/-!
# A square-root bound for survival on the binary tree

All weights are natural numbers. Stop at the first hit of height H
or of the merged state, or after H² digits. The proof is an induction
on the depth and uses only the two children of each vertex.
-/
namespace Collatz

noncomputable def Offset.score (H J : Nat) (s : Offset) : Nat :=
  20^H*s.height H + H*s.visits H J

theorem Offset.score_le {H : Nat} (s : Offset) (hb : s.gap≤H) (J : Nat) :
    s.score H J ≤ 20^H*H*(972800+1000000*(J*2^J)+40*s.gap+s.size) := by
  have hh := Nat.mul_le_mul_left (20^H) (Nat.le_trans (s.height_le H hb) (altitude_le H s.gap))
  have hv := Nat.mul_le_mul_left H (s.visits_le hb J)
  apply Nat.le_trans (Nat.add_le_add hh hv)
  exact Nat.le_of_eq (by grind)

theorem Offset.score_drop {H J : Nat} (s : Offset) (hb : s.gap<H)
    (hJ : MergerBudget J) (hne : s≠merged) :
    s.left.score H J + s.right.score H J + 2*20^H ≤ 2*s.score H J := by
  unfold score
  by_cases hk : s.gap=0
  · have hh := Nat.mul_le_mul_left (20^H) (s.height_zero (H := H) (by omega) hk)
    have hv := Nat.mul_le_mul_left H (s.visits_zero (H := H) (by omega) hJ hk hne)
    have hm := Nat.le_mul_of_pos_left (20^H) (by omega : 0<H)
    rw [Nat.mul_add,Nat.mul_left_comm _ 48,Nat.mul_comm (20^H) H] at hh
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 50,Nat.mul_left_comm _ 2] at hv
    omega
  · have hh := Nat.mul_le_mul_left (20^H) (s.height_drop (by omega) hb)
    have hv := Nat.mul_le_mul_left H (s.visits_drop (by omega) hb J)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2] at hh
    rw [Nat.mul_add,Nat.mul_left_comm _ 2] at hv
    omega

private theorem score_at_top {H : Nat} (s : Offset) (hk : s.gap=H) (J t : Nat) (ht : t≤H*H) :
    20^H*t*survivors t s ≤ 2^t*s.score H J := by
  have he := s.height_ge (H := H) (by omega)
  rw [hk] at he
  rw [Nat.mul_comm _ (survivors _ _)]
  exact Nat.mul_le_mul (survivors_le _ _) (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans ht he)) (Nat.le_add_right _ _))

theorem score_survivors {H J : Nat} (hJ : MergerBudget J) (t : Nat)
    (ht : t≤H*H) (s : Offset) (hs : s.gap≤H) :
    20^H*t*survivors t s ≤ 2^t*s.score H J := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    by_cases he : s.gap=H
    · exact score_at_top s he J _ ht
    by_cases h : s=merged
    · subst s; simp [survivors_merged]
    have ha := ih (by omega) s.left (by unfold Offset.left; split <;> simp only <;> omega)
    have hb := ih (by omega) s.right (by
      unfold Offset.right
      split
      · exact hs
      · split <;> simp only <;> omega)
    calc
      _ = 20^H*t*survivors t s.left + 20^H*t*survivors t s.right + 20^H*survivors (t+1) s := by
        rw [Nat.mul_succ,Nat.add_mul,← Nat.mul_add]
        rw [survivors]
      _ ≤ 2^t*s.left.score H J + 2^t*s.right.score H J + 20^H*2^(t+1) :=
        Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left _ (survivors_le _ _))
      _ = 2^t*(s.left.score H J + s.right.score H J + 2*20^H) := by
        rw [Nat.mul_add,Nat.mul_add,Nat.pow_succ]; ac_rfl
      _ ≤ 2^t*(2*s.score H J) := Nat.mul_le_mul_left _ (s.score_drop (by omega) hJ h)
      _ = 2^(t+1)*s.score H J := by rw [Nat.pow_succ,Nat.mul_assoc]

/-- The fraction of binary words still separated at H² is at most
(C + 40 k + floor √(|c|/3^k)) / H, with an absolute constant C. -/
theorem survivor_square :
    ∃ C : Nat, ∀ H : Nat, 0<H → ∀ s : Offset,
      H*survivors (H*H) s ≤ 2^(H*H)*(C+40*s.gap+s.size) := by
  obtain ⟨J,hJ⟩ := merger_budget
  refine ⟨972800+1000000*(J*2^J),fun H hH s => ?_⟩
  by_cases hb : s.gap≤H
  · have h := Nat.le_trans (score_survivors hJ (H*H) (Nat.le_refl _) s hb)
      (Nat.mul_le_mul_left _ (s.score_le hb J))
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<20) (n := H)) hH)
    rw [← Nat.mul_assoc (20^H*H) H, Nat.mul_assoc (20^H) H H]
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
  · rw [Nat.mul_comm H]
    exact Nat.mul_le_mul (survivors_le _ _) (by omega)

end Collatz
