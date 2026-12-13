import Collatz.Sum

/-! Finite cardinalities via the same contraction as the survival weight. -/
namespace Collatz
noncomputable section

open Classical in
def flag (p : Prop) : Nat := if p then 1 else 0

def count (N : Nat) (P : Nat → Prop) := total (fun i => flag (P i)) N

theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]

theorem flag_no {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag,h]

theorem count_empty {N : Nat} {P : Nat → Prop} (h : ∀ i < N, ¬ P i) :
    count N P = 0 :=
  (total_zero _ _).mpr fun i hi => flag_no (h i hi)

theorem count_all (N : Nat) : count N (fun _ => True) = N := by
  simp [count, flag, total_const]

theorem count_le {N : Nat} {P Q : Nat → Prop} (h : ∀ i < N, P i → Q i) :
    count N P ≤ count N Q := by
  apply total_le
  intro i hi
  by_cases e : P i
  · rw [flag_yes e, flag_yes (h i hi e)]; omega
  · rw [flag_no e]; omega

theorem count_congr {N : Nat} {P Q : Nat → Prop} (h : ∀ i < N, P i ↔ Q i) :
    count N P = count N Q :=
  Nat.le_antisymm (count_le fun i hi => (h i hi).mp)
    (count_le fun i hi => (h i hi).mpr)

theorem count_singleton {N : Nat} {P : Nat → Prop}
    (h : ∀ i < N, ∀ j < N, P i → P j → i = j) : count N P ≤ 1 := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change count n P + flag (P n) ≤ _
    by_cases e : P n
    · have z : count n P = 0 := count_empty fun i hi a =>
        Nat.ne_of_lt hi (h i (by omega) n (by omega) a e)
      rw [z, flag_yes e]; omega
    · rw [flag_no e, Nat.add_zero]
      exact ih fun i hi j hj => h i (by omega) j (by omega)

theorem count_cover {N M : Nat} {P : Nat → Prop} (Q : Nat → Nat → Prop)
    (h : ∀ i < N, P i → ∃ j < M, Q j i) :
    count N P ≤ total (fun j => count N (Q j)) M := by
  unfold count
  rw [total_swap (fun j i => flag (Q j i))]
  apply total_le
  intro i hi
  by_cases e : P i
  · obtain ⟨j,hj,he⟩ := h i hi e
    rw [flag_yes e]
    apply Nat.one_le_iff_ne_zero.mpr
    intro z
    have a := (total_zero _ _).mp z j hj
    rw [flag_yes he] at a
    contradiction
  · rw [flag_no e]; omega

/-- Count via the maximum possible multiplicity of a label. -/
theorem count_fibers {N M D : Nat} {P Q : Nat → Prop} (f : Nat → Nat)
    (lands : ∀ i < N, P i → f i < M ∧ Q (f i))
    (bound : ∀ j < M, count N (fun i => P i ∧ f i = j) ≤ D) :
    count N P ≤ D * count M Q := by
  apply Nat.le_trans (count_cover (M := M) (N := N)
    (fun j i => P i ∧ f i = j) (fun i hi e => ⟨f i, (lands i hi e).1, e, rfl⟩))
  conv => rhs; rw [count, ← total_mul]
  apply total_le
  intro j hj
  by_cases e : Q j
  · rw [flag_yes e, Nat.mul_one]
    exact bound _ hj
  · have g : count N (fun i => P i ∧ f i = j) = 0 :=
      count_empty fun i hi ⟨p,eq⟩ => e (eq ▸ (lands i hi p).2)
    rw [g]
    omega

theorem count_injection {N M : Nat} {P Q : Nat → Prop} (f : Nat → Nat)
    (lands : ∀ i < N, P i → f i < M ∧ Q (f i))
    (inj : ∀ i < N, ∀ j < N, P i → P j → f i = f j → i = j) :
    count N P ≤ count M Q := by
  rw [← Nat.one_mul (count M Q)]
  apply count_fibers f lands
  intro y _
  exact count_singleton fun i hi j hj ⟨a,ha⟩ ⟨b,hb⟩ => inj i hi j hj a b (ha.trans hb.symm)

theorem count_image {N M : Nat} (P : Nat → Prop) (f : Nat → Nat) :
    count M (fun j => ∃ i < N, P i ∧ f i = j) ≤ count N P := by
  apply Nat.le_trans (count_cover (M := N) (N := M)
    (fun i j => P i ∧ f i = j) (fun _ _ h => h))
  apply total_le
  intro i _
  by_cases e : P i
  · rw [flag_yes e]
    exact count_singleton fun _ _ _ _ h g => h.2.symm.trans g.2
  · have h : count M (fun j => P i ∧ f i = j) = 0 := count_empty fun _ _ a => e a.1
    rw [h]; omega

end
end Collatz
