import Collatz.GapWeight

/-!
# Returning to equal slopes

For large offsets the contraction pays for another excursion. For
bounded offsets use the finite words from BinaryPair. The constants
are chosen for simple integer inequalities, without optimizing them.
-/
namespace Collatz

def MergerBudget (J : Nat) : Prop :=
  ∀ s : Offset, s.gap=0 → s.size≤40000000 → survivors J s < 2^J

theorem merger_budget : ∃ J, MergerBudget J := by
  obtain ⟨J,hJ⟩ := bounded_merger (40000001*40000001)
  refine ⟨J,?_⟩
  rintro ⟨k,c⟩ hk hs
  change k=0 at hk
  subst k
  have h := Offset.size_upper ⟨0,c⟩
  change c.natAbs < _ * (3:Nat)^0 at h
  rw [Nat.pow_zero,Nat.mul_one] at h
  have ht := Nat.mul_le_mul (show (Offset.mk 0 c).size+1≤40000001 by omega)
    (show (Offset.mk 0 c).size+1≤40000001 by omega)
  exact hJ c (Nat.le_trans (Nat.le_of_lt h) ht)

theorem budget_fall (J : Nat) (s : Offset) (hne : s≠merged) :
    budget J s.left + budget J s.right ≤ 2*budget J s ∧
    (survivors J s < 2^J → budget J s.left + budget J s.right + 2 ≤ 2*budget J s) := by
  have he := budget_change J s
  rw [show survivors 0 s=1 by simp [survivors,hne],Nat.mul_one] at he
  have := survivors_le J s
  omega

noncomputable def Offset.visits (H J : Nat) (s : Offset) : Nat :=
  s.adjusted H + 1000000*20^H*budget J s

theorem Offset.visits_le (s : Offset) {H : Nat} (hb : s.gap≤H) (J : Nat) :
    s.visits H J ≤ 20^H*(972800+s.size+16*s.gap + 1000000*(J*2^J)) := by
  have h := Nat.mul_le_mul_left (1000000*20^H) (budget_le J s)
  rw [visits,Nat.mul_add (20^H),Nat.mul_left_comm (20^H) 1000000]
  rw [Nat.mul_assoc,Nat.mul_assoc] at h
  exact Nat.add_le_add (s.adjusted_le hb) (by simpa only [Nat.mul_assoc] using h)

theorem Offset.visits_drop (s : Offset) {H : Nat} (hk : 0<s.gap) (hb : s.gap<H) (J : Nat) :
    s.left.visits H J + s.right.visits H J ≤ 2*s.visits H J := by
  have h := Nat.mul_le_mul_left (1000000*20^H)
    (budget_fall J s (by intro he; rw [he] at hk; exact Nat.lt_irrefl _ hk)).1
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at h
  have := s.adjusted_drop hk hb
  unfold visits
  omega

private theorem zero_estimate (s : Offset) {H : Nat} (hH : 0<H) (hk : s.gap=0) :
    s.left.adjusted H + s.right.adjusted H + 50*20^H ≤
      20^H*(1945682+s.left.size+s.right.size) := by
  have hl : s.left.gap≤1 := by unfold Offset.left; split <;> simp [hk]
  have hr : s.right.gap≤1 := by unfold Offset.right; split <;> simp [hk]
  have h₁ := s.left.adjusted_le (H := H) (by omega)
  have h₂ := s.right.adjusted_le (H := H) (by omega)
  have h₃ : (972800+s.left.size+16*s.left.gap)+(972800+s.right.size+16*s.right.gap)+50 ≤
      1945682+s.left.size+s.right.size := by omega
  have h := Nat.mul_le_mul_left (20^H) h₃
  rw [Nat.mul_add (20^H) _ 50,Nat.mul_add (20^H) _ (972800+_+_),Nat.mul_comm (20^H) 50] at h
  omega

theorem Offset.visits_zero (s : Offset) {H J : Nat} (hH : 0<H) (hJ : MergerBudget J)
    (hk : s.gap=0) (hne : s≠merged) :
    s.left.visits H J + s.right.visits H J + 50*20^H ≤ 2*s.visits H J := by
  have hz : 20^H*s.size ≤ s.adjusted H := by
    have h := s.delay_bound
    rw [adjusted,mass,hk,weight_zero,show s.delay=0 by omega,Nat.mul_zero,Nat.add_zero s.size]
    exact Nat.le_add_left _ _
  have ha := zero_estimate s hH hk
  have hl := s.size_left
  have hr := s.size_right
  obtain ⟨h₁,h₂⟩ := budget_fall J s hne
  unfold visits
  by_cases hs : s.size≤40000000
  · have hb := Nat.mul_le_mul_left (1000000*20^H) (h₂ (hJ s hk hs))
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2] at hb
    have hg := Nat.mul_le_mul_left (20^H)
      (show 1945682+s.left.size+s.right.size≤2*s.size+2000000 by omega)
    rw [Nat.mul_add (20^H) (2*s.size),Nat.mul_left_comm _ 2] at hg
    omega
  · have hb := Nat.mul_le_mul_left (1000000*20^H) h₁
    rw [Nat.mul_add,Nat.mul_left_comm _ 2] at hb
    have hg := Nat.mul_le_mul_left (20^H)
      (show 1945682+s.left.size+s.right.size≤2*s.size by omega)
    rw [Nat.mul_left_comm _ 2] at hg
    omega

end Collatz
