import ComponentDensity.Bridge

/-!
# Delivering a positive proportion of whole families to one target

First merge all the forms at an intermediate unit z by an absolute
deadline B, then use the logarithmic clock for z. A different starting
index may use a different z. The final arrival time is common to all
forms at one index.
-/

namespace Collatz

/-- A fixed coalescence deadline and a common logarithmic arrival
deadline for the whole affine family. -/
def TimedFamily (t L x m : ℕ) (a b : ℕ → ℕ) (B k : ℕ) : Prop :=
  Synchronized L x m a b k B ∧
  ∃ j, j ≤ B + allowance t k ∧ FamilyHit L x m a b k j t

/-- The arrival estimate uses the size of the first member of the block. -/
def TimedRun (t L B u : ℕ) : Prop :=
  (∀ i, i ≤ L → steps B (u+i) = steps B u) ∧
  ∃ j, j ≤ B + allowance t u ∧ ∀ i, i ≤ L → steps j (u+i) = t

def TimedBlock (t L m r B k : ℕ) : Prop := TimedRun t L B (r+m*k)

def BlockProportion (t L m r d : ℕ) : Prop :=
  ∃ B D, 0 < D ∧ ∀ X, D ≤ X → ∃ ks : List ℕ, ks.Nodup ∧ X ≤ D*ks.length ∧
    ∀ k ∈ ks, BlockWindow L m r d X k ∧ TimedBlock t L m r B k

private theorem Route.below {V : ℕ → ℕ → Prop} {P : ℕ → ℕ → ℕ → Prop}
    (h : Route V P) (g : ℕ → ℕ) (small : ∀ X k, V X k → X ≤ g k) :
    Route V (fun k s z => z ≤ g k ∧ P k s z) := by
  obtain ⟨K,C,hK,hC,H⟩ := h
  refine ⟨K,C,hK,hC,?_⟩
  intro z X hz hx
  obtain ⟨k,s,hv,hs,hp⟩ := H z X hz hx
  have hl := Nat.le_trans (Nat.le_mul_of_pos_left _ hK) hx
  exact ⟨k,s,hv,hs,Nat.le_trans hl (small X k hv),hp⟩

private theorem LogHit.extend {t z B s n : ℕ} (h : LogHit t z)
    (ht : 0<t) (hz : z≤n) (hs : s≤B) :
    ∃ j, s+j ≤ B + allowance t n ∧ steps j z=t := by
  have hp : 0<z := by
    by_cases hzero : z=0
    · have h' := h.reaches
      rw [hzero] at h'
      obtain ⟨i,hi⟩ := h'.atTime
      have zero (a : ℕ) : steps a 0=0 := by
        induction a with
        | zero => rfl
        | succ a ih => rw [steps,ih]; rfl
      rw [zero] at hi
      omega
    · omega
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,Nat.add_le_add hs (Nat.le_trans hj (allowance_mono ht hp hz)),he⟩

theorem delivery_family {t : ℕ} (ht : 0<t)
    (h : Annular (fun z => z%3≠0 ∧ LogHit t z)) {A : ℕ → Prop} (hA : FrequentIntervals A)
    (L x m : ℕ) (a b : ℕ → ℕ) (hm : 0<m) (ha : ∀ i, i<L → 0<a i)
    (hc : ∀ i, i<L → Compatible (a i) m) :
    ∃ B, LowerDensity (fun k => 0<k ∧ A k ∧ TimedFamily t L x m a b B k) := by
  obtain ⟨W,_,H⟩ := hA.family L x m a b hm ha hc
  have R := H.below (fun k => k) (fun _ _ hv => Nat.le_of_lt hv.1)
  obtain ⟨B,F⟩ := (R.many (fun s k => steps s (x+m*k)) (fun _ _ _ hh => hh.2.1) h).lower
  refine ⟨B,F.mono ?_⟩
  rintro k ⟨hk,hk',s,z,hs,hz,hz',he,hf⟩
  obtain ⟨j,hj,e⟩ := hz.extend ht hz' hs
  refine ⟨hk,hk',fun i hi => steps_persist ((hf i hi).trans he.symm) hs,s+j,hj,?_,?_⟩
  · rw [steps_add,he,e]
  · intro i hi
    rw [steps_add,hf i hi,e]

theorem delivery_block {t : ℕ} (ht : 0<t)
    (h : Annular (fun z => z%3≠0 ∧ LogHit t z)) (L m r d : ℕ) (hm : 0<m) (hd : 0<d) :
    BlockProportion t L m r d := by
  have R := (block_route L m r d hm hd).below (fun k => r+m*k)
    (fun _ _ hv => Nat.le_of_lt hv.1)
  obtain ⟨B,D,hD,H⟩ := R.many (fun s k => steps s (r+m*k)) (fun _ _ _ hh => hh.2.anchor) h
  refine ⟨B,D,hD,?_⟩
  intro X hX
  obtain ⟨ks,hn,hl,hks⟩ := H X hX
  refine ⟨ks,hn,hl,?_⟩
  intro k hk
  obtain ⟨hv,s,z,hs,hz,hz',he⟩ := hks k hk
  obtain ⟨j,hj,e⟩ := hz.extend ht hz' hs
  refine ⟨hv,fun i hi => steps_persist ((he i hi).trans he.anchor.symm) hs,s+j,hj,?_⟩
  intro i hi
  rw [steps_add,he i hi,e]

theorem delivery_sample {t : ℕ} (ht : 0<t)
    (h : Annular (fun z => z%3≠0 ∧ LogHit t z)) {A : ℕ → Prop} (hA : FrequentIntervals A)
    (L m r : ℕ) (hm : 0<m) :
    ∃ B, LowerDensity (fun k => 0<k ∧ A k ∧ TimedBlock t L m r B k) := by
  obtain ⟨_,_,H⟩ := hA.block L m r hm
  have R := H.below (fun k => r+m*k) (fun _ k hv =>
    Nat.le_trans (Nat.le_of_lt hv.1) (Nat.le_trans (Nat.le_mul_of_pos_left k hm)
      (Nat.le_add_left _ _)))
  obtain ⟨B,F⟩ := (R.many (fun s k => steps s (r+m*k)) (fun _ _ _ hh => hh.2.anchor) h).lower
  refine ⟨B,F.mono ?_⟩
  rintro k ⟨hk,hk',s,z,hs,hz,hz',he⟩
  obtain ⟨j,hj,e⟩ := hz.extend ht hz' hs
  refine ⟨hk,hk',fun i hi => steps_persist ((he i hi).trans he.anchor.symm) hs,s+j,hj,?_⟩
  intro i hi
  rw [steps_add,he i hi,e]

theorem TimedRun.reaches {t L B u : ℕ} (h : TimedRun t L B u)
    (i : ℕ) (hi : i≤L) : Reaches (u+i) t := by
  obtain ⟨_,j,_,hj⟩ := h
  exact Reaches.of_eq (hj i hi)

theorem delivery_packed {t : ℕ} (ht : 0<t)
    (h : Annular (fun z => z%3≠0 ∧ LogHit t z)) (L m r d : ℕ) (hm : 0<m) (hd : 0<d) :
    ∃ B, Packed L m r d (TimedRun t L B) := by
  obtain ⟨B,D,hD,H⟩ := delivery_block ht h L (m*(L+1)) r d (Nat.mul_pos hm (by omega)) hd
  exact ⟨B,Packed.of_indices hm ⟨D,hD,H⟩⟩

end Collatz
