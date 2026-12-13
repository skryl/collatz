import Collatz.RelativeDensity

/-!
# The reciprocal sum of changes between two large invariant colors diverges

Every fixed dyadic cell eventually has a uniform positive proportion
of both colors if the changes have zero density. Each descendant with
the color opposite to its cell's root needs at least one change on
the way down. Sum the required changes over a finite set of cells.
-/
namespace Collatz

theorem opposite_cost {S : Nat → Prop} (hs : Invariant S) {a : Nat} (ha : ¬ S a) (k : Nat) :
    tally S (2^k*a) (2^k) ≤ dyadicCost (Changes S) a 1 k := by
  induction k with
  | zero => simp [dyadicCost,tally_one,ha]
  | succ k ih =>
    have h := (double_interval hs (2^k*a) (2^k)).1
    rw [dyadicCost,Nat.mul_one,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem invariant_cells {S : Nat → Prop} (hs : Invariant S)
    (hc : ¬ UpperDensity (Changes S)) (hd : LowerDensity S) :
    ∃ d, 0<d ∧ ∀ a, ∃ N, ∀ k, N≤k → 2^k ≤ d*tally S (2^k*a) (2^k) := by
  obtain ⟨D,hD,H⟩ := uniform_intervals hs hc hd
  obtain ⟨E,M,_,G⟩ := hd
  refine ⟨D+E,by omega,?_⟩
  intro a
  by_cases h : a=0
  · subst a
    refine ⟨M,?_⟩
    intro k hk
    rw [Nat.mul_zero]
    exact Nat.le_trans (G _ (Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)))
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · obtain ⟨N,hN⟩ := H a (by omega)
    refine ⟨N,?_⟩
    intro k hk
    rw [Nat.mul_comm (2^k) a]
    exact Nat.le_trans (hN _ (Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)))
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem dyadic_cell_sum {P : Nat → Prop} {d : Nat}
    (h : ∀ a, ∃ N, ∀ k, N≤k → 2^k ≤ d*dyadicCost P a 1 k) (m : Nat) :
    ∃ N, ∀ k, N≤k → 2^k*m ≤ d*dyadicCost P 0 m k := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := h m
    refine ⟨A+B,?_⟩
    intro k hk
    rw [dyadic_add,Nat.zero_add,Nat.mul_succ,Nat.mul_add]
    exact Nat.add_le_add (hA k (by omega)) (hB k (by omega))

theorem harmonic_changes {S : Nat → Prop} (hs : Invariant S)
    (hd : LowerDensity S) (he : LowerDensity (fun x => ¬ S x)) :
    ¬ HarmonicFinite (Changes S) := by
  intro h
  obtain ⟨D,_,H⟩ := invariant_cells hs h.sparse hd
  obtain ⟨E,_,G⟩ := invariant_cells hs.compl (by rw [changes_compl]; exact h.sparse) he
  have cell (a : Nat) : ∃ N, ∀ k, N≤k → 2^k ≤ (D+E)*dyadicCost (Changes S) a 1 k := by
    by_cases ha : S a
    · obtain ⟨N,hN⟩ := G a
      refine ⟨N,?_⟩
      intro k hk
      have hc := opposite_cost hs.compl (a := a) (fun hn => hn ha) k
      rw [changes_compl] at hc
      exact Nat.le_trans (hN k hk) (Nat.mul_le_mul (Nat.le_add_left _ _) hc)
    · obtain ⟨N,hN⟩ := H a
      refine ⟨N,?_⟩
      intro k hk
      exact Nat.le_trans (hN k hk)
        (Nat.mul_le_mul (Nat.le_add_right _ _) (opposite_cost hs ha k))
  obtain ⟨m,_,hm⟩ := h.tails (D+E)
  obtain ⟨N,hN⟩ := dyadic_cell_sum cell m
  exact Nat.not_lt_of_ge (hN N (Nat.le_refl N)) (hm N)

end Collatz
