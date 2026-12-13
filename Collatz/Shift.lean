import Collatz.Steering

/-!
The trit edits are read in reverse order. A prescribed total displacement
fixes the cut time. Bounds on earlier partial sums guarantee that a run of
ones still supplies a safe prefix at that cut.
-/
namespace Collatz

/-- At position i, going downwards, the amount left is the sum through i.
    The compulsory spend is the excess over the next cap i/4. After this
    comes an additional cost e i. This recursion spends exactly B. -/
theorem reverse_budget (e : Nat → Nat) (n B : Nat)
    (enough : total e n ≤ B) (cap : B ≤ n/4)
    (localCost : ∀ i < n, total e (i+1) ≤ i/4) :
    ∃ d : Nat → Nat, total d n = B ∧ (∀ j ≤ n, total d j ≤ j/4) ∧
      ∀ i < n, d i = (total d (i+1) - i/4) + e i := by
  induction n generalizing B with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · simp only [total]; omega
    · intro j hj
      rw [show j = 0 by omega]; exact Nat.le_refl _
    · intro i hi; omega
  | succ n ih =>
    let C := min B (n/4) - e n
    have a := localCost n (by omega)
    rw [total] at enough a
    obtain ⟨d,ed,hd,rd⟩ := ih C (by unfold C; omega) (by unfold C; omega)
      (fun i hi => localCost _ (by omega))
    let f (i : Nat) := if i = n then (B - n/4) + e n else d i
    have low : ∀ j ≤ n, total f j = total d j := by
      intro j hj
      exact total_congr fun i hi => ite_eq_right (by omega)
    have ef : total f (n+1) = B := by
      rw [total, low n (by omega), ed]
      simp only [f, ↓reduceIte, C]
      omega
    refine ⟨f, ef, ?_, ?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · rwa [ef]
      · rw [low j (by omega)]
        exact hd _ (by omega)
    · intro i hi
      by_cases g : i = n
      · rw [g,ef]; simp [f]
      · rw [low (i+1) (by omega), ← rd i (by omega)]
        exact ite_eq_right g

theorem sparse_cost {e bad : Nat → Nat} {n B : Nat}
    (cost : ∀ i < n, e i ≤ 2*bad i)
    (enough : 2*total bad n ≤ B) (cap : B ≤ n/4)
    (sparse : ∀ j ≤ n, 16*total bad j ≤ j) :
    ∃ d : Nat → Nat, total d n = B ∧ (∀ j ≤ n, total d j ≤ j/4) ∧
      ∀ i < n, d i = (total d (i+1) - i/4) + e i := by
  have h : ∀ j ≤ n, total e j ≤ 2*total bad j := by
    intro j hj
    rw [← total_mul]
    exact total_le fun i hi => cost i (by omega)
  apply reverse_budget e n B (Nat.le_trans (h _ (by omega)) enough) cap
  intro i hi
  have := h (i+1) hi
  have := sparse (i+1) hi
  omega

theorem two_thirds {s t : Nat} (h : 2*t ≤ 3*s) : 2^t ≤ 3^s := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [Nat.mul_comm 2, Nat.pow_mul, Nat.pow_mul] at a
  have b := Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) s
  rw [← Nat.pow_mul 3 2 s, Nat.mul_comm 2 s, Nat.pow_mul 3 s 2] at b
  apply Nat.le_of_not_gt
  intro e
  have g := Nat.mul_lt_mul_of_lt_of_le e (Nat.le_of_lt e)
    (Nat.two_pow_pos t)
  rw [← Nat.pow_two, ← Nat.pow_two] at g
  exact Nat.not_lt_of_le (Nat.le_trans a b) g

/-- The first J ones at or after the cut i occur no later than the
    indicated shifted positions. A later excess is measured from time 0. -/
theorem shifted_safe {n i J t H : Nat} {d : Nat → Nat}
    (below : 3^(odds n i) ≤ 2^i)
    (cap : ∀ j < J, total d j ≤ j/4)
    (early : ∀ j < J, odds n i + j + 1 ≤ odds n (i+j+2*total d j+1))
    (length : 2*t ≤ 3*J)
    (late : ∀ r ≤ H, t ≤ r → 2^(i+r) ≤ 3^(odds n (i+r))) :
    Safe (orbit n i) H := by
  intro r hr
  by_cases a : t ≤ r
  · have p := late r hr a
    rw [Nat.pow_add, odds_add, Nat.pow_add] at p
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
    exact Nat.le_trans p (Nat.mul_le_mul_right _ below)
  apply two_thirds
  let j := odds (orbit n i) r
  change 2*r ≤ 3*j
  by_cases b : j < J
  · have e := early j b
    have c := cap j b
    have l : r ≤ j+2*total d j := by
      apply Nat.le_of_not_gt
      intro f
      have z := Nat.le_trans e (odds_mono n (show i+j+2*total d j+1 ≤ i+r by omega))
      rw [odds_add] at z
      unfold j at z
      omega
    omega
  · omega

end Collatz
