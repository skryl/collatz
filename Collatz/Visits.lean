import Collatz.Counting
import Collatz.Drift
import Collatz.Moment

/-!
A prefix barrier that allows a loss by a factor A. Below this
barrier we charge the path to a smaller height at its first loss.
See notes/Parallel.md for the analytic counting estimate.
-/
namespace Collatz

def AboveSlope (A L n : Nat) : Prop := ∀ j ≤ L, 2^j ≤ A*3^(odds n j)

theorem slack_bias {A n k : Nat} (h : ∀ j < k, 2^j ≤ A*3^(odds n j)) :
    bias n k ≤ k*(A*3^(odds n k)) := by
  induction k with
  | zero => simp [bias]
  | succ k ih =>
    have bound := ih (fun j hj => h j (by omega))
    have last := h k (by omega)
    rw [odds, bias]
    rcases Nat.mod_two_eq_zero_or_one (orbit n k) with e|e
    · simp only [e, ↓reduceIte, Nat.add_zero, Nat.succ_mul]
      omega
    · simp only [e, Nat.one_ne_zero, ↓reduceIte, Nat.pow_succ, Nat.succ_mul,
        ← Nat.mul_assoc A, ← Nat.mul_assoc k]
      rw [← Nat.mul_assoc] at bound
      omega

theorem first_slack {A n L : Nat} (h : ¬ AboveSlope A L n) :
    ∃ j ≤ L, A*3^(odds n j) < 2^j ∧ ∀ i < j, 2^i ≤ A*3^(odds n i) := by
  induction L with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_, fun i hi => by omega⟩
    apply Nat.lt_of_not_ge
    exact fun e => h (fun i hi => by rwa [show i = 0 by omega])
  | succ L ih =>
    by_cases good : AboveSlope A L n
    · refine ⟨L+1, Nat.le_refl _, ?_, fun i hi => good i (by omega)⟩
      apply Nat.lt_of_not_ge
      intro e
      apply h
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact e
      · exact good j (by omega)
    · obtain ⟨j,hj,f⟩ := ih good
      exact ⟨j,by omega,f⟩

theorem slack_smaller {A L n M m : Nat} (hn : n < M) (hl : L*A ≤ M)
    (hm : 2*M ≤ A*m) (h : ¬ AboveSlope A L n) : ∃ j ≤ L, orbit n j < m := by
  obtain ⟨j,hj,lo,prev⟩ := first_slack h
  refine ⟨j,hj,?_⟩
  have size : n+j*A < A*m := by
    have := Nat.mul_le_mul_right A hj
    omega
  apply Nat.lt_of_mul_lt_mul_left
  calc
    2^j*orbit n j = 3^(odds n j)*n + bias n j := affine n j
    _ ≤ 3^(odds n j)*n + j*(A*3^(odds n j)) :=
          Nat.add_le_add_left (slack_bias prev) _
    _ = 3^(odds n j)*(n+j*A) := by rw [Nat.mul_add]; ac_rfl
    _ < 3^(odds n j)*(A*m) := Nat.mul_lt_mul_of_pos_left size (Nat.pow_pos (by decide))
    _ = (A*3^(odds n j))*m := by ac_rfl
    _ ≤ 2^j*m := Nat.mul_le_mul_right _ (Nat.le_of_lt lo)

theorem visits_transfer {x : Nat → Nat} {N A L M m : Nat}
    (h : Parallel x N) (hl : L*A ≤ M) (hm : 2*M ≤ A*m) :
    hits x N M ≤ count M (AboveSlope A L) +
                   total (fun j => hits (forward x j) N m) (L+1) := by
  have a := injection_test (x := x) (h 0) (fun n => flag (AboveSlope A L n)) M
  apply Nat.le_trans _ (Nat.add_le_add a (Nat.le_refl _))
  unfold hits
  rw [total_swap (fun j i => if forward x j i < m then 1 else 0), ← total_add]
  apply total_le
  intro i _
  by_cases hi : x i < M
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_cases good : AboveSlope A L (x i)
    · rw [flag_yes good]
      omega
    · obtain ⟨j,hj,small⟩ := slack_smaller hi hl hm good
      have s : forward x j i < m := small
      apply Nat.one_le_iff_ne_zero.mpr
      intro bad
      have z := Nat.eq_zero_of_add_eq_zero_left bad
      have e := (total_zero _ _).mp z j (by omega)
      rw [ite_eq_left s] at e
      contradiction
  · simp [hi]

/-- The numerical moment bounds, once the exact convolutions have been
supplied. Growth by a factor 2^(1/12500) or 2^(31/5000) per digit suffices. -/
theorem moment_rates :
    20001^12500 < 2*20000^12500 ∧ 10043^5000 < 2^31*10000^5000 := by
  decide +kernel

theorem count_rates :
    3^63092 < 2^100000 ∧ 2^100000 < 3^63093 ∧
    8^100000 < 2^141504*3^100000 ∧
    2^73696*3^100000 < 5^100000 := by
  decide +kernel

end Collatz
