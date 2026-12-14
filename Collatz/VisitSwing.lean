import Collatz.VisitDrop

/-!
# Controlling correlation with a bounded increment

On the left child, a hold changes the delay by at most one.
At a move the full gap pays for the change of the exponential
weight. The finite budget stops changing at sufficiently high gaps.
-/
namespace Collatz

private theorem pending_adjacent (n : Nat) (x : Int) :
    pending (n+1) x ≤ pending n x+1 ∧ pending n x ≤ pending (n+1) x+1 := by
  induction n generalizing x with
  | zero =>
    have := pending_le (0+1) x
    simp only [show pending 0 x=1 by rfl]
    omega
  | succ n ih =>
    rw [pending,show pending (n+1) x = (if x%2=0 then pending n (x/2)+1 else 0) by rfl]
    have := ih (x/2)
    split <;> omega

private theorem delay_left (s : Offset) (he : s.delta%2=0) :
    s.left.delay ≤ s.delay+1 ∧ s.delay ≤ s.left.delay+2 := by
  by_cases hk : s.gap=0
  · simp [Offset.left,he,Offset.delay,hk]
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (order_pos (by omega : 0<s.gap)))
  rw [← Nat.add_one] at hv
  have h := pending_adjacent v (s.delta/2)
  simp only [Offset.left,he,ite_true,Offset.delay,ite_eq_right hk,hv,
    show pending (v+1) s.delta=pending v (s.delta/2)+1 by rw [pending,ite_eq_left he]]
  omega

theorem Offset.adjusted_swing (s : Offset) {H : Nat} (hb : s.gap<H) :
    s.adjusted H ≤ s.left.adjusted H + 6000000*(weight H s.gap*s.load) ∧
    s.left.adjusted H ≤ s.adjusted H + 6000000*(weight H s.gap*s.load) := by
  by_cases he : s.delta%2=0
  · have hl : s.left.gap=s.gap := by simp [left,he]
    have h₁ := s.size_left
    have h₂ := delay_left s he
    have h₃ : s.size+4*s.delay ≤ (s.left.size+4*s.left.delay)+3000000*s.load := by
      unfold load; omega
    have h₄ : s.left.size+4*s.left.delay ≤ (s.size+4*s.delay)+3000000*s.load := by
      unfold load; omega
    have h₅ := Nat.mul_le_mul_left (weight H s.gap) h₃
    have h₆ := Nat.mul_le_mul_left (weight H s.gap) h₄
    rw [Nat.mul_add _ _ (3000000*s.load),Nat.mul_left_comm _ 3000000] at h₅ h₆
    unfold adjusted mass
    rw [hl]
    omega
  · have hl : s.left.gap=s.gap+1 := by simp [left,he]
    have hw : weight H s.left.gap ≤ weight H s.gap := by
      rw [hl]
      have := weight_step hb
      omega
    have h₁ := s.size_left
    have h₂ := s.delay_bound
    have h₃ := s.left.delay_bound
    have h₄ : s.size+4*s.delay+24320*(s.gap+40) ≤ 3000000*s.load := by
      rw [load,ite_eq_right he]
      clear hw
      omega
    have h₅ : s.left.size+4*s.left.delay+24320*(s.left.gap+40) ≤ 3000000*s.load := by
      rw [load,ite_eq_right he]
      clear hw h₄
      rw [hl] at h₃ ⊢
      omega
    have h₆ := Nat.mul_le_mul_left (weight H s.gap) h₄
    have h₇ := Nat.mul_le_mul hw h₅
    rw [Nat.mul_add _ _ (24320*_),Nat.mul_comm _ (24320*_),Nat.mul_left_comm _ 3000000] at h₆ h₇
    have h₈ := rebate_le (Nat.le_of_lt hb)
    have h₉ := rebate_le (H := H) (k := s.left.gap) (by omega)
    unfold adjusted mass rebate at *
    omega

theorem Offset.gap_step (s : Offset) :
    s.left.gap≤s.gap+1 ∧ s.gap≤s.left.gap+1 ∧ s.right.gap≤s.gap+1 ∧ s.gap≤s.right.gap+1 := by
  unfold left right
  split <;> simp only
  · omega
  · split <;> simp only <;> omega

theorem budget_far (j : Nat) (s : Offset) (hk : j≤s.gap) :
    budget j s = j*2^j := by
  have hs (i : Nat) (u : Offset) (h : i<u.gap) : survivors i u=2^i := by
    induction i generalizing u with
    | zero =>
      have ne : u≠merged := by intro he; subst u; exact Nat.lt_irrefl 0 h
      simp [survivors,ne]
    | succ i ih =>
      have := u.gap_step
      rw [survivors,ih _ (by omega),ih _ (by omega),Nat.pow_succ]; omega
  induction j with
  | zero => simp [budget]
  | succ j ih =>
    rw [budget,ih (by omega),hs _ _ (by omega),Nat.pow_succ]
    grind

theorem weight_near {H k J : Nat} (hb : k≤H) (hj : k≤J) :
    20^H ≤ 20^J*weight H k := by
  have ha : 20^H=20^k*20^(H-k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hb]
  have h := Nat.pow_le_pow_right (by decide : 0<20) hj
  have g := Nat.le_mul_of_pos_right (20^J) (Nat.pow_pos (by decide : 0<19) (n := k))
  rw [ha,weight,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans h g)

def visitFactor (J : Nat) := 6000000+1000000*(J*2^J)*20^J

private theorem budget_swing (s : Offset) {H : Nat} (hb : s.gap<H) (J : Nat) :
    let d := 1000000*(J*2^J)*20^J*(weight H s.gap*s.load)
    1000000*20^H*budget J s.left ≤ 1000000*20^H*budget J s + d ∧
    1000000*20^H*budget J s ≤ 1000000*20^H*budget J s.left + d := by
  dsimp only
  by_cases h : s.gap≤J
  · have hv := Nat.le_trans (weight_near (Nat.le_of_lt hb) h)
      (Nat.mul_le_mul_left (20^J) (Nat.le_mul_of_pos_right (weight H s.gap)
        (by unfold Offset.load; omega : 0<s.load)))
    have ht := Nat.mul_le_mul_left (1000000*(J*2^J)) hv
    rw [Nat.mul_right_comm 1000000 (J*_),
      ← Nat.mul_assoc (1000000*(J*2^J))] at ht
    have := Nat.mul_le_mul_left (1000000*20^H) (budget_le J s.left)
    have := Nat.mul_le_mul_left (1000000*20^H) (budget_le J s)
    omega
  · have := s.gap_step
    rw [budget_far J s (by omega),budget_far J s.left (by omega)]
    omega

theorem Offset.visits_swing (s : Offset) {H J : Nat} (hb : s.gap<H)
    (hj : MergerBudget J) (hn : s≠merged) :
    s.left.visits H J ≤ s.visits H J + (visitFactor J*100000000)*s.drop H J ∧
    s.visits H J ≤ s.left.visits H J + (visitFactor J*100000000)*s.drop H J := by
  have hv := Nat.mul_le_mul_left (visitFactor J) (s.load_drop hb hj hn)
  rw [← Nat.mul_assoc (visitFactor J) 100000000] at hv
  have h := budget_swing s hb J
  dsimp only at h
  have ha := s.adjusted_swing hb
  unfold visitFactor at *
  rw [Nat.add_mul] at hv
  unfold visits
  omega

end Collatz
