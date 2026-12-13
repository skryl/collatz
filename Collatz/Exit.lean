import Collatz.Closed

/-!
A shortcut trajectory cannot spend more than twice the bit length, up
to an additive constant, entirely in [M,3M] for M > 1. A single interval
of that duration below the upper wall is enough to certify descent.
-/
namespace Collatz

theorem no_strip_return {M n d : Nat} (hm : 1 < M) (hd : 0 < d)
    (h : Inside M n d) (e : orbit n d = n) : False := by
  let P (x : Nat) := ∃ i ≤ d, orbit n i = x
  obtain ⟨i,hi,lo⟩ := choose_min (orbit n) d
  obtain ⟨j,hj,hi'⟩ := choose_min (fun t => 3*M-orbit n t) d
  have a := h i hi
  have b := h j hj
  have bounds : ∀ x, P x → orbit n i ≤ x ∧ x ≤ orbit n j := by
    rintro x ⟨t,ht,rfl⟩
    have u := h _ ht
    have l := hi' t ht
    exact ⟨lo t ht,by omega⟩
  have forward : ∀ x, P x → P (step x) := by
    rintro x ⟨t,ht,rfl⟩
    rcases Nat.eq_or_lt_of_le ht with rfl|lt
    · rw [e]
      exact ⟨1,hd,rfl⟩
    · exact ⟨t+1,lt,rfl⟩
  have backward : ∀ x, P x → ∃ y, P y ∧ step y = x := by
    rintro x ⟨t,ht,rfl⟩
    cases t with
    | zero =>
      refine ⟨orbit n (d-1),⟨d-1,by omega,rfl⟩,?_⟩
      change orbit n (d-1+1) = n
      rwa [Nat.sub_add_cancel hd]
    | succ t => exact ⟨orbit n t,⟨t,by omega,rfl⟩,rfl⟩
  have c : ClosedStrip P (orbit n i) (orbit n j) :=
    ⟨by omega,by omega,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,bounds,forward,backward⟩
  have z := closed_strip_small c
  omega

theorem inside_distinct {M n k i j : Nat} (hm : 1 < M) (h : Inside M n k)
    (hi : i ≤ k) (hj : j ≤ k) (e : orbit n i = orbit n j) : i = j := by
  have aux {u v : Nat} (le : v ≤ k) (lt : u < v)
      (eq : orbit n u = orbit n v) : False := by
    apply no_strip_return (n := orbit n u) (d := v-u) hm (by omega)
    · apply inside_tail
      rw [Nat.add_sub_of_le (Nat.le_of_lt lt)]
      exact fun t ht => h _ (Nat.le_trans ht le)
    · rw [orbit, ← run_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
      exact eq.symm
  rcases Nat.lt_trichotomy i j with l|r|g
  · exact False.elim (aux hj l e)
  · exact r
  · exact False.elim (aux hi g e.symm)

/-- The path may start anywhere. A closed interval includes both walls. -/
theorem no_long_corridor {M k : Nat} (hm : 1 < M) (wide : 2*M < 2^k)
    (n : Nat) : ¬ Inside M n (2*k+1) := by
  intro h
  have x : k+2 ≤ count (3*M+1) (fun y => Inside M y k) := by
    rw [← count_all (k+2)]
    apply count_injection (orbit n)
    · intro i hi _
      have u := h i (by omega)
      refine ⟨by omega, inside_tail ?_⟩
      exact fun j hj => h j (by omega)
    · intro i hi j hj _ _ e
      exact inside_distinct hm h (by omega) (by omega) e
  have y := corridor_capacity wide
  omega

theorem corridor_exit {M k : Nat} (hm : 1 < M) (wide : 2*M < 2^k) (n : Nat) :
    ∃ j ≤ 2*k+1, orbit n j < M ∨ 3*M < orbit n j := by
  apply Classical.byContradiction
  intro bad
  apply no_long_corridor hm wide n
  intro j hj
  exact ⟨Nat.le_of_not_gt (fun l => bad ⟨j,hj,Or.inl l⟩),
    Nat.le_of_not_gt (fun r => bad ⟨j,hj,Or.inr r⟩)⟩

/-- Applied at any time in a trajectory which has not descended. -/
theorem survivor_rise {n k i : Nat} (hn : 1 < n) (wide : 2*n < 2^k)
    (alive : Alive n (i+(2*k+1))) :
    ∃ j ≤ 2*k+1, 3*n < orbit n (i+j) := by
  obtain ⟨j,hj,e⟩ := corridor_exit hn wide (orbit n i)
  rw [orbit, ← run_add] at e
  exact ⟨j,hj,e.resolve_left (Nat.not_lt_of_le (alive _ (by omega)))⟩

/-- Only the upper wall needs checking during one interval. -/
theorem descent_of_window {n k i : Nat} (hn : 1 < n) (wide : 2*n < 2^k)
    (window : ∀ j ≤ 2*k+1, orbit n (i+j) ≤ 3*n) :
    ∃ t ≤ i+(2*k+1), orbit n t < n := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,hj,e⟩ := survivor_rise (i := i) hn wide
    (fun t ht => Nat.le_of_not_gt fun l => bad ⟨t,ht,l⟩)
  exact Nat.not_lt_of_le (window j hj) e

def UpperWindows : Prop :=
  ∀ n, 1 < n → ∀ k, 2*n < 2^k → ∃ i, ∀ j ≤ 2*k+1, orbit n (i+j) ≤ 3*n

theorem conjecture_iff_upper_windows : Conjecture ↔ UpperWindows := by
  constructor
  · intro h n hn _ _
    obtain ⟨t,ht⟩ := h n (by omega)
    obtain ⟨i,hi⟩ := ordinary_hits ht
    refine ⟨i,fun j _ => ?_⟩
    unfold orbit at hi
    rw [orbit, run_add, hi]
    exact Nat.le_trans (low_trap (by decide : 1 ≤ 2) j) (by omega)
  · intro h
    apply conjecture_iff_descent.mpr
    intro n hn
    have w := Nat.lt_pow_self (n := 2*n) (by decide : 1 < 2)
    obtain ⟨i,u⟩ := h n hn _ w
    obtain ⟨t,_,g⟩ := descent_of_window hn w u
    exact ⟨t,g⟩

theorem first_high_odd {n M t : Nat} (start : n ≤ 3*M) (finish : 3*M < orbit n t) :
    ∃ j < t, orbit n j % 2 = 1 ∧ 2*M < orbit n j ∧ orbit n j ≤ 3*M := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_of_le start finish)
  | succ t ih =>
    by_cases a : 3*M < orbit n t
    · obtain ⟨j,hj,b⟩ := ih a
      exact ⟨j,by omega,b⟩
    · refine ⟨t,by omega,?_⟩
      change 3*M < step (orbit n t) at finish
      unfold step at finish
      split at finish <;> omega

theorem survivor_high_odd {n k : Nat} (hn : 1 < n) (wide : 2*n < 2^k)
    (alive : Alive n (2*k+1)) :
    ∃ j < 2*k+1, orbit n j % 2 = 1 ∧ 2*n < orbit n j ∧ orbit n j ≤ 3*n := by
  obtain ⟨t,ht,h⟩ := survivor_rise (i := 0) hn wide (by simpa using alive)
  rw [Nat.zero_add] at h
  obtain ⟨j,hj,odd⟩ := first_high_odd (by omega : n ≤ 3*n) h
  exact ⟨j,by omega,odd⟩

end Collatz
