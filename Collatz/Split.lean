import Collatz.Escape

/-!
A parity-only test for escape. Positive cycles form a separate, purely
periodic obstruction, including the ordinary 1 ↔ 2 shortcut cycle.
-/
namespace Collatz

theorem period_odds {m d : Nat} (e : orbit m d = m) (t : Nat) :
    odds m (d*t) = odds m d * t := by
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    rw [Nat.mul_succ, odds_add, period_mult e, ih, Nat.mul_succ]

theorem cycle_deficit {m d : Nat} (hm : 0 < m) (hd : 0 < d) (e : orbit m d = m) :
    3^(odds m d) < 2^d := by
  have a := affine m d
  rw [e] at a
  have b : 3^(odds m d) ≤ 2^d := Nat.le_of_mul_le_mul_right (by omega) hm
  have g : 2^d % 2 = 0 := by
    cases d with
    | zero => omega
    | succ d => rw [Nat.pow_succ]; omega
  have := odd_pow (odds m d)
  omega

theorem power_dominates {a b : Nat} (ha : 0 < a) (h : a < b) (N : Nat) :
    ∃ t, N * a^t < b^t := by
  have aux (t : Nat) : (a+t)*a^t ≤ a*b^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e : (a+t+1)*a ≤ (a+t)*b := by
        have g := Nat.mul_le_mul_left (a+t) h
        rw [Nat.mul_succ] at g
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_assoc]
      rw [Nat.mul_right_comm, Nat.mul_right_comm a (b^t)]
      exact Nat.le_trans (Nat.mul_le_mul_right _ e) (by
        rw [Nat.mul_right_comm, Nat.mul_right_comm a b]
        exact Nat.mul_le_mul_right b ih)
  let t := a*N
  refine ⟨t, Nat.lt_of_mul_lt_mul_left (a := a) ?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (show a*N < a+t by unfold t; omega) (Nat.pow_pos ha))
    (aux t)

theorem safe_forever_pos {n : Nat} (h : SafeForever n) : 0 < n := by
  cases n with
  | zero => have a := h 1; simp [odds, orbit, run] at a
  | succ => omega

/-- Even an eventual cycle would force a prefix of slope less than one. -/
theorem safe_tail_fresh {n i : Nat} (h : SafeForever (orbit n i)) : Fresh n := by
  let m := orbit n i
  have hm : 0 < m := safe_forever_pos h
  have g : Fresh m := by
    apply Classical.byContradiction
    intro hf
    obtain ⟨j,d,hd,he⟩ := repeat_of_not_fresh hf
    have a := cycle_deficit (orbit_pos hm j) hd he
    obtain ⟨t,ht⟩ := power_dominates (Nat.pow_pos (by decide)) a (3^(odds m j))
    have hk : 2^(j+d*t) ≤ 3^(odds m (j+d*t)) := h _
    rw [odds_add, period_odds he, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul] at hk
    have b := Nat.mul_le_mul_right ((2^d)^t) (Nat.two_pow_pos j)
    omega
  apply escapes_fresh
  intro B
  obtain ⟨K,hK⟩ := fresh_escapes g B
  refine ⟨i+K, ?_⟩
  intro j hj
  have a := hK (j-i) (by omega)
  unfold m at a
  rw [orbit, ← run_add, Nat.add_sub_of_le (by omega : i ≤ j)] at a
  exact a

theorem escape_iff_safe_tail (n : Nat) :
    Escapes n ↔ ∃ i, SafeForever (orbit n i) :=
  ⟨fun h => fresh_safe_tail (escapes_fresh h), fun ⟨_,h⟩ => fresh_escapes (safe_tail_fresh h)⟩

def EveryDeficit : Prop := ∀ n, 0 < n → ∃ k, 3^(odds n k) < 2^k

theorem no_escape_iff_deficit :
    (∀ n, ¬ Escapes n) ↔ EveryDeficit := by
  constructor
  · intro h n _
    have g : ¬ SafeForever (orbit n 0) := fun e => h n ((escape_iff_safe_tail n).mpr ⟨0,e⟩)
    simpa [SafeForever, orbit, run] using g
  · intro h n hn
    obtain ⟨i,hf⟩ := (escape_iff_safe_tail n).mp hn
    obtain ⟨k,e⟩ := h _ (safe_forever_pos hf)
    exact Nat.not_lt_of_ge (hf k) e

def NoHighCycles : Prop := ∀ m d, 2 < m → 0 < d → orbit m d ≠ m

theorem low_trap {m : Nat} (hm : m ≤ 2) (t : Nat) : orbit m t ≤ 2 := by
  induction t with
  | zero => exact hm
  | succ t ih =>
    change step (orbit m t) ≤ 2
    unfold step
    split <;> omega

theorem conjecture_iff_split :
    Conjecture ↔ EveryDeficit ∧ NoHighCycles := by
  constructor
  · intro h
    have small (n : Nat) (hn : 0 < n) : ∃ K, ∀ j ≥ K, orbit n j ≤ 2 := by
      obtain ⟨t,ht⟩ := h n hn
      obtain ⟨K,hK⟩ := ordinary_hits ht
      refine ⟨K, ?_⟩
      intro j hj
      have g := low_trap (show orbit n K ≤ 2 by omega) (j-K)
      rw [orbit, ← run_add, Nat.add_sub_of_le hj] at g
      exact g
    constructor
    · apply no_escape_iff_deficit.mp
      intro n hn
      obtain ⟨t,ht⟩ := hn 3
      have hp : 0 < n := by
        cases n with
        | zero => have := ht t (Nat.le_refl _); rw [zero_orbit] at this; omega
        | succ => omega
      obtain ⟨j,hj⟩ := small n hp
      have := ht (max t j) (by omega)
      have := hj (max t j) (by omega)
      omega
    · intro m d hm hd e
      obtain ⟨t,ht⟩ := small m (by omega)
      obtain ⟨j,hj,hx⟩ := periodic_large_time hd e t
      have := ht j hj
      omega
  · rintro ⟨h,g⟩ n hn
    have nf : ¬ Fresh n := fun a => no_escape_iff_deficit.mpr h n (fresh_escapes a)
    obtain ⟨i,d,hd,e⟩ := repeat_of_not_fresh nf
    have low : orbit n i ≤ 2 := Nat.le_of_not_gt fun l => g _ _ l hd e
    have hp := orbit_pos hn i
    obtain ⟨t,ht⟩ := orbit_ordinary n i
    rcases (show orbit n i = 1 ∨ orbit n i = 2 by omega) with eq|eq
    · exact ⟨t, ht.trans eq⟩
    · exact ⟨t+1, by rw [run, ht, eq]; rfl⟩

end Collatz
