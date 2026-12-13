import Collatz.Corridor

/-!
A cycle contained in [M,3M] has M = 1. The two neighbors formed by
the images of the extremes stay adjacent until their first parity
mismatch. Tracking this one gap forces a difference of powers equal to 1.
-/
namespace Collatz

structure ClosedStrip (P : Nat → Prop) (a b : Nat) : Prop where
  pos : 0 < a
  narrow : b ≤ 3*a
  low : P a
  high : P b
  bounds : ∀ x, P x → a ≤ x ∧ x ≤ b
  forward : ∀ x, P x → P (step x)
  backward : ∀ x, P x → ∃ y, P y ∧ step y = x

structure Neighbors (P : Nat → Prop) (x y : Nat) : Prop where
  left : P x
  right : P y
  order : x < y
  empty : ∀ z, P z → x < z → z < y → False

variable {P : Nat → Prop} {a b x y : Nat}

theorem strip_rule (c : ClosedStrip P a b) (hx : P x) :
    (x%2 = 0 ∧ 2*a ≤ x ∧ 2*step x = x) ∨
    (x%2 = 1 ∧ x < 2*a ∧ 2*step x = 3*x+1) := by
  have z := c.bounds _ (c.forward _ hx)
  have u := c.narrow
  unfold step at z ⊢
  split at z <;> split <;> omega

theorem strip_extremes (c : ClosedStrip P a b) :
    a%2 = 1 ∧ b%2 = 0 ∧ 2*step a = 3*a+1 ∧ 2*step b = b := by
  have p := c.pos
  have h := c.bounds _ c.low
  have f := c.bounds _ (c.forward _ c.low)
  have g := c.bounds _ (c.forward _ c.high)
  have r := strip_rule c c.low
  have s := strip_rule c c.high
  omega

theorem first_neighbors (c : ClosedStrip P a b) :
    Neighbors P (step b) (step a) := by
  obtain ⟨_,_,e,f⟩ := strip_extremes c
  have narrow := c.narrow
  refine ⟨c.forward _ c.high,c.forward _ c.low,by omega,?_⟩
  intro z hz l r
  obtain ⟨u,hu,rfl⟩ := c.backward z hz
  have t := c.bounds u hu
  have j := strip_rule c hu
  omega

theorem move_neighbors (c : ClosedStrip P a b) (p : Neighbors P x y)
    (same : x%2 = y%2) :
    Neighbors P (step x) (step y) ∧
      2*(step y-step x) = 3^(x%2)*(y-x) := by
  have hx := c.bounds _ p.left
  have hy := c.bounds _ p.right
  have h := p.order
  have ax := strip_rule c p.left
  have ay := strip_rule c p.right
  constructor
  · refine ⟨c.forward _ p.left,c.forward _ p.right,by omega,?_⟩
    intro z hz l r
    obtain ⟨u,hu,rfl⟩ := c.backward z hz
    have au := strip_rule c hu
    have m := c.bounds u hu
    have w := c.narrow
    exact p.empty u hu (by omega) (by omega)
  · rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;>
      simp only [Nat.pow_zero,Nat.pow_one,Nat.one_mul] <;> omega

theorem split_neighbors (c : ClosedStrip P a b) (p : Neighbors P x y)
    (diff : x%2 ≠ y%2) : step x = b ∧ y = 2*a := by
  have h := p.order
  have ax := strip_rule c p.left
  have ay := strip_rule c p.right
  obtain ⟨u,hu,eu⟩ := c.backward _ c.high
  obtain ⟨v,hv,ev⟩ := c.backward _ c.low
  have au := strip_rule c hu
  have av := strip_rule c hv
  have bx := c.bounds _ (c.forward _ p.left)
  have bu := c.bounds _ hu
  have bv := c.bounds _ hv
  have w := c.pos
  have l : u ≤ x := Nat.le_of_not_gt fun t => p.empty _ hu t (by omega)
  have r : y ≤ v := Nat.le_of_not_gt fun t => p.empty _ hv (by omega) t
  omega

/-- Track the gap to the first crossing. Equal parities consume one
    factor of two from the gap, so this process terminates. -/
theorem crossing_gap (c : ClosedStrip P a b) (p : Neighbors P x y) (k : Nat)
    (stop : ¬ 2^k ∣ y-x) :
    ∃ t s, 2^t*(2*(3*a-b)+1) = 3^s*(y-x) ∧ (t = 0 → y = 2*a) := by
  induction k generalizing x y with
  | zero => simp at stop
  | succ k ih =>
    by_cases e : x%2 = y%2
    · obtain ⟨q,r⟩ := move_neighbors c p e
      have next : ¬ 2^k ∣ step y-step x := by
        intro h
        have d := Nat.mul_dvd_mul_left 2 h
        rw [r, ← Nat.pow_succ'] at d
        exact stop ((((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).dvd_of_dvd_mul_left d)
      obtain ⟨t,s,g,_⟩ := ih q next
      refine ⟨t+1,s+x%2,?_,by omega⟩
      rw [Nat.pow_succ', Nat.mul_assoc, g, Nat.mul_left_comm, r, Nat.pow_add, Nat.mul_assoc]
    · obtain ⟨f,z⟩ := split_neighbors c p e
      have ax := strip_rule c p.left
      have ay := strip_rule c p.right
      have h := p.order
      have w := c.narrow
      exact ⟨0,1,by simp only [Nat.pow_one,Nat.pow_zero,Nat.one_mul]; omega,fun _ => z⟩

theorem threes_mod_eight (s : Nat) : 3^s%8 = 1 ∨ 3^s%8 = 3 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with e|e <;> rw [e] <;> decide

theorem strip_identity {t s u : Nat} (h : 2^(t+1)*(2*u+1) = 3^s*(u+1)) : t = 0 := by
  have c := ((by decide : Nat.Coprime 2 3).pow_left (t+1)).pow_right s
  obtain ⟨r,e⟩ := c.dvd_of_dvd_mul_left (show 2^(t+1) ∣ 3^s*(u+1) by
    rw [← h]; exact Nat.dvd_mul_right _ _)
  have a : 2*u+1 = 3^s*r := by
    rw [e, Nat.mul_left_comm (3^s)] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
  have f : r ∣ 2*u+1 := by rw [a]; exact Nat.dvd_mul_left _ _
  have g : r ∣ u+1 := by rw [e]; exact Nat.dvd_mul_left _ _
  have d := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd g 2) f
  rw [show 2*(u+1)-(2*u+1) = 1 by omega] at d
  have j := Nat.dvd_one.mp d
  rw [j,Nat.mul_one] at a e
  cases t with
  | zero => rfl
  | succ t =>
    have b : 3^s+1 = 8*2^t := by
      rw [Nat.pow_succ',Nat.pow_succ'] at e
      omega
    have r := threes_mod_eight s
    omega

theorem closed_strip_small (c : ClosedStrip P a b) : a = 1 := by
  have q := first_neighbors c
  have stop := Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt q.order)
    (Nat.lt_pow_self (by decide : 1 < 2))
  obtain ⟨t,s,e,h⟩ := crossing_gap c q _ stop
  obtain ⟨_,_,f,g⟩ := strip_extremes c
  have w := c.narrow
  have z : 2^(t+1)*(2*(3*a-b)+1) = 3^s*(3*a-b+1) := by
    rw [Nat.pow_succ', Nat.mul_assoc, e, Nat.mul_left_comm]
    rw [show 2*(step a-step b) = 3*a-b+1 by omega]
  have := h (strip_identity z)
  omega

end Collatz
