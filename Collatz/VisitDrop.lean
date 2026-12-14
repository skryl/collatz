import Collatz.GapZero

/-!
# How the two values of the visit score can differ

The expected decrease at a positive gap pays a fraction of the
weighted size. On moves it also pays a fraction of the weighted gap.
At zero the finite merger budget provides an absolute decrease.
-/
namespace Collatz

def Offset.load (s : Offset) : Nat :=
  s.size + 1 + if s.delta%2=0 then 0 else s.gap

noncomputable def Offset.drop (H J : Nat) (s : Offset) : Nat :=
  2*s.visits H J - (s.left.visits H J + s.right.visits H J)

theorem Offset.drop_eq (s : Offset) {H J : Nat} (hb : s.gap<H)
    (hj : MergerBudget J) (hn : s≠merged) :
    s.left.visits H J + s.right.visits H J + s.drop H J = 2*s.visits H J := by
  unfold drop
  by_cases h : s.gap=0
  · have := s.visits_zero (H := H) (by omega) hj h hn
    omega
  · have := s.visits_drop (by omega) hb J
    omega

private theorem move_margin {l r w a b c x y k : Nat} (hl : 20*l=19*w)
    (hr : 19*r=20*w) (ha : 100*a ≤ 71*c+300) (hb : 100*b ≤ 123*c+300)
    (hx : x ≤ 4*(k+2)) (hy : y ≤ 4*k) :
    100*(l*(a+4*x)+r*(b+4*y))+w*(c+1+(k+1)) ≤ 100*(2*(w*c)+64*(k+2)*w) := by
  have h₁ := Nat.mul_le_mul_left w ha
  have h₂ := Nat.mul_le_mul_left w hb
  have h₃ := Nat.mul_le_mul_left w hx
  have h₄ := Nat.mul_le_mul_left w hy
  have g₁ := congrArg (fun z => z*(a+4*x)) hl
  have g₂ := congrArg (fun z => z*(b+4*y)) hr
  grind

theorem Offset.adjusted_margin (s : Offset) {H : Nat} (hk : 0<s.gap) (hb : s.gap<H) :
    100*(s.left.adjusted H + s.right.adjusted H) + weight H s.gap*s.load ≤
      200*s.adjusted H := by
  by_cases he : s.delta%2=0
  · have hl : s.left.gap=s.gap := by simp [left,he]
    have hr : s.right.gap=s.gap := by simp [right,he]
    have h : 100*((s.left.size+4*s.left.delay)+(s.right.size+4*s.right.delay)) + s.load ≤
        200*(s.size+4*s.delay) := by
      have := s.holding hk he
      have := s.size_left
      have := s.size_right
      rw [load,ite_eq_left he]
      omega
    have g := Nat.mul_le_mul_left (weight H s.gap) h
    rw [Nat.mul_add,Nat.mul_left_comm _ 100,Nat.mul_add (weight _ _),
      Nat.mul_left_comm _ 200] at g
    unfold adjusted mass
    rw [hl,hr]
    omega
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [← Nat.add_one] at hk'
    have hl : s.left.gap=k+2 := by simp [left,he,hk']
    have hr : s.right.gap=k := by simp [right,he,hk']
    have hm := move_margin (weight_step (H := H) (k := k+1) (by omega))
      (weight_step (H := H) (k := k) (by omega)).symm s.size_left s.size_right
      (show s.left.delay ≤ 4*(k+2) by rw [← hl]; exact s.left.delay_bound)
      (show s.right.delay ≤ 4*k by rw [← hr]; exact s.right.delay_bound)
    have h₀ := rebate_le (H := H) (k := k+1) (by omega)
    have h₁ := rebate_le (H := H) (k := k+2) (by omega)
    have h₂ := rebate_le (H := H) (k := k) (by omega)
    have hc := rebate_curve (H := H) (k := k) (by omega)
    rw [show k+1+1=k+2 by rfl] at hm
    unfold adjusted mass load
    rw [hl,hr,hk',s.delay_odd he,Nat.mul_zero,Nat.add_zero s.size,ite_eq_right he]
    omega

theorem Offset.drop_zero (s : Offset) {H J : Nat} (hh : 0<H)
    (hj : MergerBudget J) (hn : s≠merged) (hk : s.gap=0) :
    50*20^H ≤ s.drop H J := by
  have := s.visits_zero hh hj hk hn
  unfold drop
  omega

theorem Offset.load_drop (s : Offset) {H J : Nat} (hb : s.gap<H)
    (hj : MergerBudget J) (hn : s≠merged) :
    weight H s.gap*s.load ≤ 100000000*s.drop H J := by
  have hd := s.drop_eq hb hj hn
  have hg := Nat.mul_le_mul_left (1000000*20^H) (budget_fall J s hn).1
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at hg
  by_cases hk : s.gap=0
  · have hv := s.drop_zero (H := H) (by omega) hj hn hk
    have hm : 100*(s.left.adjusted H+s.right.adjusted H) ≤
        194*(20^H*s.size)+194600000*20^H := by
      have hl : s.left.gap≤1 := by unfold left; split <;> simp [hk]
      have hr : s.right.gap≤1 := by unfold right; split <;> simp [hk]
      have h₁ := s.left.adjusted_le (H := H) (by omega)
      have h₂ := s.right.adjusted_le (H := H) (by omega)
      have hs : 100*((972800+s.left.size+16*s.left.gap) +
          (972800+s.right.size+16*s.right.gap)) ≤ 194*s.size+194600000 := by
        have := s.size_left
        have := s.size_right
        omega
      have g := Nat.mul_le_mul_left (20^H) hs
      rw [Nat.mul_left_comm _ 100,Nat.mul_add,Nat.mul_add (20^H) (194*_),
        Nat.mul_left_comm _ 194,Nat.mul_comm _ 194600000] at g
      omega
    have hz : 20^H*s.size ≤ s.adjusted H := by
      have h := s.delay_bound
      rw [adjusted,mass,hk,weight_zero,show s.delay=0 by omega,Nat.mul_zero,Nat.add_zero s.size]
      exact Nat.le_add_left _ _
    have he : s.load=s.size+1 := by simp [load,hk]
    rw [hk,weight_zero,he,Nat.mul_succ]
    unfold visits at hd
    omega
  · have := s.adjusted_margin (by omega) hb
    unfold visits at hd
    omega

theorem Offset.visits_control (s : Offset) {H J : Nat} (hb : s.gap<H)
    (hj : MergerBudget J) (hn : s≠merged) :
    s.visits H J ≤ 100000000*s.drop H J + (972800+1000000*(J*2^J))*20^H := by
  have hc : s.size+4*s.delay ≤ s.load+24320*(s.gap+40) := by
    have := s.delay_bound
    unfold load
    omega
  have hv := Nat.mul_le_mul_left (weight H s.gap) hc
  rw [Nat.mul_add _ s.load,Nat.mul_comm _ (24320*_)] at hv
  have h := s.load_drop hb hj hn
  have hr := rebate_le (Nat.le_of_lt hb)
  have hg := Nat.mul_le_mul_left (1000000*20^H) (budget_le J s)
  rw [Nat.mul_right_comm 1000000 (20^H) (J*2^J)] at hg
  rw [visits,adjusted,mass,Nat.add_mul]
  unfold rebate at *
  omega

end Collatz
