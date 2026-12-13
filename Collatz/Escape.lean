import Collatz.Correction
import Collatz.Obstruction

/-!
Escape, distinctness, and a parity-only tail. The implication from escape
to an infinite safe tail is where the sparse contraction is used.
-/
namespace Collatz

def Fresh (n : Nat) : Prop := ∀ i j, orbit n i = orbit n j → i = j

def Escapes (n : Nat) : Prop := ∀ B, ∃ K, ∀ j ≥ K, B ≤ orbit n j

def SafeForever (n : Nat) : Prop := ∀ k, 2^k ≤ 3^(odds n k)

theorem odds_add (n i j : Nat) : odds n (i+j) = odds n i + odds (orbit n i) j := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    rw [Nat.add_succ, odds, ih, odds, Nat.add_assoc]
    rw [orbit, run_add]

theorem fresh_parallel {n : Nat} (h : Fresh n) (N : Nat) : Parallel (orbit n) N := by
  intro k i _ j _ e
  have a : orbit n (i+k) = orbit n (j+k) := by rw [orbit, run_add, run_add step n j k]; exact e
  have := h _ _ a
  omega

theorem fresh_shift {n : Nat} (h : Fresh n) (j : Nat) : Fresh (orbit n j) := by
  intro a b e
  have g : orbit n (j+a) = orbit n (j+b) := by
    rw [orbit, run_add, run_add step n j b]
    exact e
  have := h _ _ g
  omega

theorem fresh_escapes {n : Nat} (h : Fresh n) : Escapes n := by
  intro B
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases g : ∃ i, orbit n i = B
    · obtain ⟨i,hi⟩ := g
      refine ⟨max K (i+1), ?_⟩
      intro j hj
      have a := hK j (by omega)
      have b : orbit n j ≠ B := by
        intro e
        have := h j i (e.trans hi.symm)
        omega
      omega
    · refine ⟨K, ?_⟩
      intro j hj
      have a := hK j hj
      have b : orbit n j ≠ B := fun e => g ⟨j,e⟩
      omega

theorem period_mult {m d : Nat} (e : orbit m d = m) (t : Nat) :
    orbit m (d*t) = m := by
  induction t with
  | zero => simp [orbit, run]
  | succ t ih =>
    rw [Nat.mul_succ, orbit, run_add]
    exact (congrArg (fun z => orbit z d) ih).trans e

theorem periodic_large_time {m d : Nat} (hd : 0 < d) (e : orbit m d = m) (t : Nat) :
    ∃ j ≥ t, orbit m j = m := by
  have := Nat.mul_le_mul_right t hd
  exact ⟨d*t, by omega, period_mult e t⟩

theorem repeat_of_not_fresh {n : Nat} (h : ¬ Fresh n) :
    ∃ i d, 0 < d ∧ orbit (orbit n i) d = orbit n i := by
  have g : ∃ i j, orbit n i = orbit n j ∧ i ≠ j := by simpa [Fresh] using h
  obtain ⟨i,j,eq,ne⟩ := g
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · refine ⟨i,j-i,by omega,?_⟩
    rw [orbit, ← run_add, Nat.add_sub_of_le (Nat.le_of_lt l)]
    exact eq.symm
  · refine ⟨j,i-j,by omega,?_⟩
    rw [orbit, ← run_add, Nat.add_sub_of_le (Nat.le_of_lt l)]
    exact eq

theorem escapes_fresh {n : Nat} (h : Escapes n) : Fresh n := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,d,hd,e⟩ := repeat_of_not_fresh bad
  obtain ⟨K,hK⟩ := h (orbit n i+1)
  obtain ⟨j,hj,hx⟩ := periodic_large_time hd e K
  have a := hK (i+j) (by omega)
  rw [show orbit n (i+j) = orbit n i by rw [orbit, run_add]; exact hx] at a
  omega

/-- Concatenating deficient words gives arbitrarily long words of slope at most 1. -/
theorem chain_deficits {n : Nat} (h : ∀ i, ¬ SafeForever (orbit n i)) (K : Nat) :
    ∃ j ≥ K, 3^(odds n j) ≤ 2^j := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _, by simp [odds]⟩
  | succ K ih =>
    obtain ⟨i,hi,he⟩ := ih
    have a : ∃ d, 3^(odds (orbit n i) d) < 2^d := by simpa [SafeForever] using h i
    obtain ⟨d,hd⟩ := a
    have p : d ≠ 0 := by intro e; subst d; simp [odds] at hd
    refine ⟨i+d, by omega, ?_⟩
    rw [odds_add, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul he (Nat.le_of_lt hd)

/-- Every escaping path has a suffix whose every prefix is safe. -/
theorem fresh_safe_tail {n : Nat} (h : Fresh n) : ∃ i, SafeForever (orbit n i) := by
  obtain ⟨J,hJ⟩ := fresh_escapes h (256^64)
  let m := orbit n J
  have hh : Fresh m := fresh_shift h J
  have ht (i : Nat) : 256^64 ≤ orbit m i := by
    have a := hJ (J+i) (by omega)
    rw [orbit, run_add] at a
    exact a
  apply Classical.byContradiction
  intro hf
  have a (i : Nat) : ¬ SafeForever (orbit m i) := by
    intro g
    apply hf
    exact ⟨J+i, by rw [orbit, run_add]; exact g⟩
  obtain ⟨K,hK⟩ := fresh_escapes hh (2*m+1)
  obtain ⟨j,hj,he⟩ := chain_deficits a K
  have b := bounded_distortion (fresh_parallel hh j) (fun i _ => ht i)
  have c := Nat.mul_le_mul_right m he
  have u := Nat.mul_le_mul_left (2^j) (hK j hj)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^j) 2] at u
  have := Nat.two_pow_pos j
  omega

end Collatz
