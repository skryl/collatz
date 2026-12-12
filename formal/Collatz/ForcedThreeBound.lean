import Collatz.ForcedThreeTable

/-!
# Propagating the two bounds at each inverse depth
-/

namespace Collatz.Carry.Forced.Three

private noncomputable abbrev fullE (n : ℕ) := (pairEnvelope n).1
private noncomputable abbrev partE (n : ℕ) := (pairEnvelope n).2

private theorem full_eq (n : ℕ) :
    fullE (n+1) = max (partE (n+1))
      (3 * (if worst (n+1) = worst n + 2 then partE n else fullE n) +
        2^worst (n+1)) := by
  unfold fullE partE
  rw [pairEnvelope]

private theorem part_eq (n : ℕ) :
    2 * partE (n+1) = 6 * fullE n + 2^worst (n+1) := by
  have hp := cost_strict n
  have he : 2 ^ worst (n+1) = 2 ^ (worst (n+1)-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ worst (n+1))]
  unfold fullE partE
  rw [pairEnvelope]
  dsimp only
  omega

theorem simple (n : ℕ) :
    (pairEnvelope (n+1)).1 ≤ 3 * (pairEnvelope n).1 + 2^worst (n+1) := by
  change fullE (n+1) ≤ 3 * fullE n + 2^worst (n+1)
  have hp : partE n ≤ fullE n := pairEnvelope_snd_le n
  have hs := part_eq n
  rw [full_eq]
  apply max_le
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [hs, mul_add, ← mul_assoc]
    exact Nat.add_le_add_left (by rw [two_mul]; exact Nat.le_add_right _ _) _
  · split <;> omega

/-- The second bound also controls the full error whenever the actual
cost is strictly below the exponent in the row. -/
structure Holds (n a b k : ℕ) : Prop where
  cost : worst n ≤ k
  full : (pairEnvelope n).1 ≤ a
  part : (pairEnvelope n).2 ≤ b
  below : worst n < k → (pairEnvelope n).1 ≤ b

private theorem jump {a b k n : ℕ} (h : Holds n a b k)
    (hk : worst (n+1) = k+2) :
    (pairEnvelope (n+1)).1 ≤ max (3*a + 2*2^k) (3*b + 4*2^k) := by
  have hr : (if worst (n+1) = worst n + 2 then partE n else fullE n) ≤ b := by
    split
    · exact h.part
    · exact h.below (by have := h.cost; omega)
  have hc : fullE n ≤ a := h.full
  have hs := part_eq n
  rw [hk,pow_add] at hs
  change fullE (n+1) ≤ _
  rw [full_eq]
  apply max_le_max
  · omega
  · have : 2 ^ worst (n+1) = 2^k * 2^2 := by rw [hk,pow_add]
    omega

private theorem bad {a b k n : ℕ} (h : Holds n a b k)
    (ht : a < 40*2^k) (hb : 16 * 2^worst (n+1) ≤ (pairEnvelope (n+1)).1) :
    let x := max (3*a + 2*2^k) (3*b + 4*2^k)
    (64*2^k ≤ x → Holds (n+1) x (3*a + 2*2^k) (k+2)) ∧
    (x < 64*2^k → Holds (n+1) (3*a + 2*2^k) (3*a + 2^k) (k+1)) := by
  have hx := h.full
  have hs := simple n
  have hp : 2 * (pairEnvelope (n+1)).2 = 6 * (pairEnvelope n).1 + 2^worst (n+1) :=
    part_eq n
  have hk : worst (n+1) ≤ k+2 := by
    by_contra! hw
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k+3 ≤ worst (n+1) by omega)
    rw [pow_add] at this
    omega
  have hu := Nat.pow_le_pow_right (n := 2) (by decide) hk
  rw [pow_add] at hu
  have hl : worst (n+1) ≤ k+1 → (pairEnvelope (n+1)).1 ≤ 3*a + 2*2^k := by
    intro hh
    have := Nat.pow_le_pow_right (n := 2) (by decide) hh
    rw [pow_add] at this
    omega
  have hu' := fun h' => jump h h'
  dsimp only
  constructor
  · intro _
    refine ⟨hk,?_,by omega,fun hj => hl (by omega)⟩
    rcases hk.eq_or_lt with hj | hj
    · exact hu' hj
    · exact le_trans (hl (by omega)) (le_max_left _ _)
  · intro hlt
    have h₁ : worst (n+1) ≤ k+1 := by
      by_contra! hf
      have hi := hu' (by omega)
      rw [show worst (n+1)=k+2 by omega,pow_add] at hb
      omega
    have := Nat.pow_le_pow_right (n := 2) (by decide) h₁
    rw [pow_add] at this
    refine ⟨h₁, hl h₁, by omega, fun hj => ?_⟩
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show worst (n+1) ≤ k by omega)
    omega

/-- The row with all three bounds scaled by a common power of two. -/
def Scaled (n d : ℕ) (r : Row) : Prop :=
  Holds n (r.a*2^d) (r.b*2^d) (r.k+d)

theorem step_good {n d : ℕ} {r : Row} (hn : 1 ≤ n) (h : Scaled n d r)
    (hv : Valid r) : Scaled (n+1) (d+3) r := by
  obtain ⟨hl,_,ha,hb⟩ := hv
  have hl' := Nat.mul_le_mul_right (2^d) hl
  have ha' := Nat.mul_le_mul_right (2^d) ha
  have hb' := Nat.mul_le_mul_right (2^d) hb
  rw [mul_assoc] at hl' ha'
  obtain ⟨hk,hf,_,_⟩ := h
  have hi : worst (n+1) ≤ r.k+(d+3) := by have := cost_three hn; omega
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hi
  rw [← add_assoc,pow_add,pow_add] at hp
  unfold Scaled
  rw [pow_add,← mul_assoc,← mul_assoc]
  have hs := simple n
  have hh := pairEnvelope_snd_le (n+1)
  exact ⟨hi, by omega, by omega, fun _ => by omega⟩

theorem step_bad {n d : ℕ} {r : Row} (h : Scaled n d r) (hv : Valid r)
    (hb : 16*2^worst (n+1) ≤ (pairEnvelope (n+1)).1) : Scaled (n+1) d r.next := by
  have ht := Nat.mul_lt_mul_of_pos_right hv.2.1 (show 0 < 2^d by positivity)
  rw [mul_assoc,← pow_add] at ht
  obtain ⟨h₁,h₂⟩ := bad h ht hb
  let u := 2^r.k
  let x := max (3*r.a+2*u) (3*r.b+4*u)
  have hx : x*2^d = max (3*(r.a*2^d) + 2*2^(r.k+d)) (3*(r.b*2^d) + 4*2^(r.k+d)) := by
    unfold x u
    rw [pow_add,max_mul_of_nonneg _ _ (Nat.zero_le _)]
    congr 1 <;> ring
  have hu : 64*u*2^d = 64*2^(r.k+d) := by unfold u; rw [pow_add,mul_assoc]
  have ha : (3*r.a+2*u)*2^d = 3*(r.a*2^d)+2*2^(r.k+d) := by
    unfold u; rw [pow_add]; ring
  unfold Scaled
  by_cases hh : 64*u ≤ x
  · have he := Nat.mul_le_mul_right (2^d) hh
    rw [hu,hx] at he
    have hr : r.next = ⟨x,3*r.a+2*u,r.k+2⟩ := ite_eq_left hh
    rw [hr]
    dsimp only
    rw [hx,ha,add_right_comm]
    exact h₁ he
  · have he := Nat.mul_lt_mul_of_pos_right (not_le.mp hh) (show 0 < 2^d by positivity)
    rw [hu,hx] at he
    have hr : r.next = ⟨3*r.a+2*u,3*r.a+u,r.k+1⟩ := ite_eq_right hh
    rw [hr]
    dsimp only
    rw [ha,show (3*r.a+u)*2^d = 3*(r.a*2^d)+2^(r.k+d) by unfold u; rw [pow_add]; ring,
      add_right_comm]
    exact h₂ he

end Collatz.Carry.Forced.Three
