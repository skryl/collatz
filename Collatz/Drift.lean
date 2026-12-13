import Collatz.Survival

/-!
Compare the multiplicative part 3^s / 2^k of the affine map with 1.
Until the first deficit, the error divided by 3^s is at most s/3.
This bound holds at the first deficit as well.
-/
namespace Collatz

def bias (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    if orbit n k % 2 = 0 then bias n k else 3*bias n k + 2^k

/-- The ordinary integer error in the numerator of the affine formula. -/
theorem affine (n k : Nat) :
    2^k * orbit n k = 3^(odds n k) * n + bias n k := by
  induction k with
  | zero => simp [orbit, run, odds, bias]
  | succ k ih =>
    change 2^(k+1) * step (orbit n k) = _
    rw [Nat.pow_succ, Nat.mul_assoc, odds, bias]
    rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e
    · have a : 2 * step (orbit n k) = orbit n k := by simp [step, e]; omega
      simp only [a, e, ↓reduceIte, Nat.add_zero, ih]
    · have a : 2 * step (orbit n k) = 3 * orbit n k + 1 := by simp [step, e]; omega
      simp only [a, e, Nat.one_ne_zero, ↓reduceIte, Nat.pow_succ, Nat.mul_add,
        Nat.mul_one, Nat.mul_left_comm (2^k) 3, ih]
      rw [Nat.mul_right_comm (3^_) 3 n]
      omega

def Safe (n k : Nat) : Prop := ∀ j ≤ k, 2^j ≤ 3^(odds n j)

theorem safe_alive {n k : Nat} (h : Safe n k) : Alive n k := by
  intro j hj
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  rw [affine]
  exact Nat.le_trans (Nat.mul_le_mul_right n (h j hj)) (Nat.le_add_right _ _)

/-- All proper prefixes have slope at least one. The slope at k can be smaller. -/
theorem bias_bound {n k : Nat} (h : ∀ j < k, 2^j ≤ 3^(odds n j)) :
    3 * bias n k ≤ odds n k * 3^(odds n k) := by
  induction k with
  | zero => simp [bias]
  | succ k ih =>
    have last := h k (Nat.lt_succ_self _)
    have bound := ih (fun j hj => h j (by omega))
    rw [odds, bias]
    rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e
    · simpa only [e, ↓reduceIte, Nat.add_zero] using bound
    · simp only [e, Nat.one_ne_zero, ↓reduceIte, Nat.pow_succ, Nat.add_mul, Nat.one_mul,
        ← Nat.mul_assoc (odds n k)]
      omega

/-- Equal endpoints and equal numbers of odd steps force close inputs.
    Only the smaller input needs a bound on its proper prefixes. -/
theorem fiber_span {n m k : Nat} (hn : ∀ j < k, 2^j ≤ 3^(odds n j))
    (hs : odds n k = odds m k) (he : orbit n k = orbit m k) :
    m ≤ n + odds n k / 3 := by
  have eq := affine m k
  rw [← he, ← hs, affine] at eq
  have h := bias_bound hn
  rw [Nat.mul_comm (odds n k) (3^_)] at h
  have hh : 3*m ≤ 3*n + odds n k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 3) (n := odds n k) (by decide))
    rw [Nat.mul_add, Nat.mul_left_comm (3^_) 3, Nat.mul_left_comm (3^_) 3]
    omega
  omega

theorem first_deficit {n k : Nat} (h : ¬ Safe n k) :
    ∃ t ≤ k, 3^(odds n t) < 2^t ∧ ∀ j < t, 2^j ≤ 3^(odds n j) := by
  induction k with
  | zero => simp [Safe, odds] at h
  | succ k ih =>
    by_cases a : Safe n k
    · refine ⟨k+1, Nat.le_refl _, ?_, fun j hj => a j (by omega)⟩
      apply Nat.lt_of_not_ge
      intro e
      apply h
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact e
      · exact a j (by omega)
    · obtain ⟨t, ht, he⟩ := ih a
      exact ⟨t, by omega, he⟩

theorem survival_obstruction {n k : Nat} (ha : Alive n k) (hf : ¬ Safe n k) :
    ∃ t ≤ k, 3^(odds n t) < 2^t ∧
      3*((2^t - 3^(odds n t))*n) ≤ odds n t * 3^(odds n t) := by
  obtain ⟨t, ht, hd, hs⟩ := first_deficit hf
  have l := Nat.mul_le_mul_left (2^t) (ha t ht)
  rw [affine] at l
  refine ⟨t, ht, hd, ?_⟩
  have := bias_bound hs
  rw [Nat.sub_mul]
  omega

theorem survival_small {n k : Nat} (ha : Alive n k) (hf : ¬ Safe n k) :
    3*n < k * 2^k := by
  obtain ⟨t, ht, hd, he⟩ := survival_obstruction ha hf
  have sl := Nat.le_trans (odds_le n t) ht
  have tl := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have kp : 0 < k := by
    apply Nat.lt_of_not_ge
    intro h
    have : t = 0 := by omega
    subst t
    simp [odds] at hd
  have a := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_lt_of_le hd tl) sl kp
  rw [Nat.mul_comm _ k, Nat.mul_comm _ (odds n t)] at a
  have b := Nat.mul_le_mul_right n (show 1 ≤ 2^t - 3^(odds n t) by omega)
  omega


/-- True survival above a sufficiently large starting value confines every
    prefix slope to [1/2,∞), even after the first deficit. -/
theorem alive_band {n k : Nat} (ha : Alive n k) (hk : k ≤ n) :
    3*bias n k ≤ 2*(odds n k * 3^(odds n k)) ∧ 2^k ≤ 2*3^(odds n k) := by
  induction k with
  | zero => simp [odds, bias]
  | succ k ih =>
    obtain ⟨b,c⟩ := ih (fun j hj => ha j (by omega)) (by omega)
    have a : 3*bias n (k+1) ≤ 2*(odds n (k+1) * 3^(odds n (k+1))) := by
      rw [odds, bias]
      rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e
      · simpa only [e, ↓reduceIte, Nat.add_zero] using b
      · simp only [e, Nat.one_ne_zero, ↓reduceIte, Nat.pow_succ, Nat.add_mul, Nat.one_mul,
          ← Nat.mul_assoc (odds n k)]
        omega
    refine ⟨a, Nat.le_of_mul_le_mul_right ?_ (show 0 < n by omega)⟩
    have l := Nat.mul_le_mul_left (2^(k+1)) (ha (k+1) (Nat.le_refl _))
    rw [affine] at l
    have r := Nat.mul_le_mul_right (3^(odds n (k+1))) (Nat.le_trans (odds_le n _) hk)
    rw [Nat.mul_comm n] at r
    rw [Nat.mul_assoc]
    omega

end Collatz
