import Collatz.Placement

/-!
# Transfer of interval and deadline bounds through affine maps

All constants in Supply are chosen before the target and the location.
The relation P is evaluated on the progression index, time and target.
-/

namespace Collatz

def Supply (w m : Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ d : Nat, 0 < d → ∃ K C : Nat, 0 < K ∧ 0 < C ∧
    ∀ z X : Nat, z%3 ≠ 0 → K*z ≤ X →
      ∃ k t : Nat, Window d X (w+m*k) ∧ 2^t*z ≤ C*(w+m*k) ∧ P k t z

/-- Progression starts which reach the prescribed target. -/
def Located (w m : Nat) : Prop :=
  Supply w m (fun k t z => steps t (w+m*k) = z)

private def loss (d w m y n : Nat) : Nat :=
  2*d*m*y + (2*d+1)*n*(w+m)

/-- Pull a narrower interval back through the linear change of scale.
The loss accounts for both intercepts and the rounding to integers. -/
private theorem pull_window {d w m y n X k : Nat} (hm : 0 < m) (hn : 0 < n)
    (hX : loss d w m y n ≤ X)
    (h : Window (2*d) (w+m*(X/n+1)) (w+m*k)) :
    0 < k ∧ Window d X (y+n*k) := by
  obtain ⟨hl,hu⟩ := h
  have hlt : X/n+1 < k := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hl)
  have hp : X < n*k := Nat.lt_trans (Nat.lt_mul_div_succ X hn)
    (Nat.mul_lt_mul_of_pos_left hlt hn)
  refine ⟨Nat.lt_trans (Nat.succ_pos _) hlt,by omega,?_⟩
  have h₁ : n*(w+m*(X/n+1)) ≤ n*(w+m)+m*X := by
    calc
      _ = n*(w+m)+m*(X/n*n) := by grind
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self X n)) _
  have h₂ : 2*d*m*(n*k) ≤ n*(2*d*(w+m*k)) := by
    rw [show 2*d*m*(n*k)=n*(2*d*(m*k)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have h₃ : loss d w m y n ≤ m*X := Nat.le_trans hX (Nat.le_mul_of_pos_left X hm)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*m by omega)
  calc
    _ = 2*d*m*y + 2*d*m*(n*k) := by grind
    _ ≤ 2*d*m*y + n*(2*d*(w+m*k)) := Nat.add_le_add_left h₂ _
    _ ≤ 2*d*m*y + n*((2*d+1)*(w+m*(X/n+1))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
    _ = 2*d*m*y + (2*d+1)*(n*(w+m*(X/n+1))) := by ac_rfl
    _ ≤ 2*d*m*y + (2*d+1)*(n*(w+m)+m*X) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h₁) _
    _ = loss d w m y n + (2*d+1)*(m*X) := by unfold loss; grind
    _ ≤ m*X + (2*d+1)*(m*X) := Nat.add_le_add_right h₃ _
    _ = _ := by grind

/-- Change the measured progression from w+m*k to y+n*k, adding a
fixed prefix of i steps to the clock. -/
theorem Supply.map {w m y n i : Nat} {P Q : Nat → Nat → Nat → Prop}
    (h : Supply w m P) (hm : 0 < m) (hn : 0 < n)
    (f : ∀ k t z, P k t z → Q k (i+t) z) : Supply y n Q := by
  intro d hd
  obtain ⟨K,C,hK,hC,H⟩ := h (2*d) (by omega)
  refine ⟨n*K + loss d w m y n, 2^i*C*(w+m), Nat.add_pos_left (Nat.mul_pos hn hK) _,
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hC) (by omega),?_⟩
  intro z X hz hX
  have hz' : 0 < z := by omega
  have hl : loss d w m y n ≤ X :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_mul_of_pos_right _ hz') hX)
  have hscaled : K*z ≤ w+m*(X/n+1) := by
    have hle : n*K*z ≤ X := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hX
    have hh : K*z ≤ X/n := (Nat.le_div_iff_mul_le hn).mpr (by
      rw [show K*z*n=n*K*z by ac_rfl]; exact hle)
    have := Nat.le_mul_of_pos_left (X/n+1) hm
    omega
  obtain ⟨k,t,hw,ht,hf⟩ := H z _ hz hscaled
  obtain ⟨hk,hw'⟩ := pull_window hm hn hl hw
  refine ⟨k,i+t,hw',?_,f k t z hf⟩
  have hle : w+m*k ≤ (w+m)*(y+n*k) := by
    calc
      _ ≤ w*k + m*k := Nat.add_le_add_right (Nat.le_mul_of_pos_right w hk) _
      _ = (w+m)*k := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_left _ hn)
        (Nat.le_add_left _ _))
  calc
    _ = 2^i*(2^t*z) := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^i*(C*(w+m*k)) := Nat.mul_le_mul_left _ ht
    _ ≤ 2^i*(C*((w+m)*(y+n*k))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
    _ = _ := by ac_rfl

/-- A statement for the subprogression indexed by s+p*k suffices. -/
theorem Supply.expand {y n s p : Nat} {P : Nat → Nat → Nat → Prop}
    (h : Supply (y+n*s) (n*p) (fun k t z => P (s+p*k) t z)) : Supply y n P := by
  intro d hd
  obtain ⟨K,C,hK,hC,H⟩ := h d hd
  refine ⟨K,C,hK,hC,?_⟩
  intro z X hz hX
  obtain ⟨k,t,hw,ht,hf⟩ := H z X hz hX
  refine ⟨s+p*k,t,?_⟩
  rw [show y+n*(s+p*k)=y+n*s+n*p*k by grind]
  exact ⟨hw,ht,hf⟩

private theorem located_minus_one {q : Nat} (hq : q%2=1) : Located (q-1) q := by
  intro d hd
  obtain ⟨K,C,hK,hC,H⟩ := place_minus_one hq hd
  refine ⟨K,C,hK,hC,?_⟩
  intro z X hz hX
  obtain ⟨y,hw,⟨k,hk⟩,t,he,ht⟩ := H z X hz hX
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [Nat.mul_succ] at hk
    refine ⟨k,t,?_⟩
    dsimp only
    rw [show q-1+q*k=y by omega]
    exact ⟨hw,ht,he⟩

/-- Every stride M admits some progression with stride 3*M whose first
term is coprime to three and which has the uniform location property. -/
private theorem located_seed {M : Nat} (hm : 0 < M) :
    ∃ w, w%3 ≠ 0 ∧ Located w (3*M) := by
  obtain ⟨s,a,he⟩ := factor_two hm
  let q := 3*(2*a+1)
  have hq : q%2=1 := by unfold q; omega
  have hu (i : Nat) : (2^i*(q-1))%3 ≠ 0 := by
    induction i with
    | zero => rw [Nat.pow_zero, Nat.one_mul]; unfold q; omega
    | succ i ih => rw [Nat.pow_succ', Nat.mul_assoc]; omega
  refine ⟨2^s*(q-1),hu s,?_⟩
  rw [he, Nat.mul_left_comm 3]
  change Located _ (2^s*q)
  apply Supply.map (i := s) (located_minus_one hq) (by omega)
    (Nat.mul_pos (Nat.two_pow_pos s) (by omega))
  intro k t z h
  rw [Nat.mul_assoc, ← Nat.mul_add, steps_add, steps_halve]
  exact h

/-- For every target prime to three, a start in any requested progression
can be placed in every sufficiently distant relative interval, with a
bounded additive number of steps beyond the halving lower bound. -/
theorem located_progression (w m : Nat) (hm : 0 < m) : Located w m := by
  obtain ⟨B,hB⟩ := uniform_progression m w 0 hm
  obtain ⟨z,hz,hu⟩ := located_seed (Nat.mul_pos hm (Nat.pow_pos (by decide : 0 < 6) (n := B)))
  obtain ⟨s,_,i,hi,he⟩ := hB z hz
  obtain ⟨c,_,hd,hf⟩ := steps_affine i (w+m*s)
  obtain ⟨v,hv⟩ := Nat.dvd_trans hd (Nat.pow_dvd_pow 6 hi)
  have hpos : 0 < v := by
    by_cases h : v=0
    · have := Nat.pow_pos (n := B) (by decide : 0 < 6)
      rw [h,Nat.mul_zero] at hv
      omega
    · omega
  let p := 2^i*(3*v)
  have hp : 0 < p := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  apply Supply.expand (s := s) (p := p)
  apply Supply.map (i := i) hu
    (Nat.mul_pos (by decide) (Nat.mul_pos hm (Nat.pow_pos (by decide)))) (Nat.mul_pos hm hp)
  intro k t x h
  rw [steps_add, show w+m*(s+p*k)=w+m*s+2^i*(m*(3*v)*k) by unfold p; grind, hf, he]
  rwa [show c*(m*(3*v)*k)=3*(m*6^B)*k by rw [hv]; ac_rfl]

end Collatz
