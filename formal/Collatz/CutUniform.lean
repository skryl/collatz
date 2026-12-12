import Collatz.CutPrescribed

/-!
# Uniform excess bounds and limits of the single-count approach
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

open Carry

/-- The cut has already collapsed to one, leaving only zero on its left. -/
theorem empty_when_short {a k : ℕ} (h : 2^k ≤ 3^a) :
    shared k (ternary a k) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨⟨x,hx,rfl⟩,y,hy,_,he⟩ := mem_shared.mp hp
  have hone : ternary a k ≤ 1 := ternary_le_iff.mpr (by simpa)
  have hh : 0 < ternary a k := lt_ternary_iff.mpr (by simp)
  have hz (t : ℕ) : shortcut^[t] 0 = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply',ih]; rfl
  have hy' := Bias.iter_pos (show 0 < y by omega) k
  have ho := congrArg Prod.fst he
  simp only [label, show x = 0 by omega, hz] at ho
  omega

private theorem count_band {a k u P : ℕ} (hu : 11*k ≤ 20*u)
    (h : ∀ s ∈ Icc u (u+k/300), Band a k s P) :
    k ≤ 300*(P+1) * excess a k := by
  let S := (shared k (ternary a k)).filter fun p => 11*k ≤ 20*p.2
  let I (p : ℕ × ℕ) := Icc (p.2-P) p.2
  have ht : Icc u (u+k/300) ⊆ S.biUnion I := by
    intro s hs
    obtain ⟨p,hp,hl,hr⟩ := h s hs
    have := (mem_Icc.mp hs).1
    exact mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,by omega⟩,mem_Icc.mpr ⟨by omega,hl⟩⟩
  have hb : (Icc u (u+k/300)).card ≤ S.card * (P+1) := by
    refine ((card_le_card ht).trans card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _p ∈ S, (P+1) := by
        apply sum_le_sum
        intro p _
        unfold I
        rw [Nat.card_Icc]
        omega
      _ = _ := by simp
  change k ≤ 300 * (P+1) * S.card
  rw [mul_assoc, mul_comm (P+1)]
  rw [Nat.card_Icc] at hb
  omega

/-- No cut-dependent onset is necessary through a depth of 3k/5. -/
theorem uniform_excess (hf : ¬ Conjecture) :
    ∃ A c K : ℕ, ∀ k ≥ K, ∀ a ≥ A, 5*a ≤ 3*k → k ≤ c * excess a k := by
  obtain ⟨κ,hκ,_,he⟩ := root_exists
  have h₁ : 1 < κ := by linarith
  obtain ⟨A,P,h⟩ := subcritical_band hf
  obtain ⟨K,hK⟩ := h h₁ he (β:=61/101) (by norm_num)
    (by linarith [(root_bounds h₁ he).2])
  refine ⟨A,300*(P+1),K+1000,?_⟩
  intro k hk a ha hi
  apply count_band (u:=max a ((11*k+19)/20)) (by omega)
  intro s hs
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  apply hK k (by omega) a s ha (by omega)
  have := show 101*(s:ℝ) ≤ 61*k by exact_mod_cast (show 101*s ≤ 61*k by omega)
  linarith

/-- On this whole range of moving cuts, the orbit of 1 alone forces
a linear excess. Hence it cannot be used for a sublinear test. -/
theorem forced_excess :
    ∃ K : ℕ, ∀ k ≥ K, ∀ a : ℕ, 3*k ≤ 10*a → 5*a ≤ 3*k →
      k ≤ 5700 * excess a k := by
  obtain ⟨κ,hκ,_,he⟩ := root_exists
  have h₁ : 1 < κ := by linarith
  obtain ⟨D,hD⟩ := unconditional_band h₁ he (b:=821/500)
    (by linarith [(root_bounds h₁ he).2])
  refine ⟨2000*(D+10),?_⟩
  intro k hk a ha hi
  apply count_band (P:=18) (u:=max a ((11*k+19)/20)) (by omega)
  intro s hs
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  apply hD a k s (by omega) (by omega)
  have ht : 1000*(s:ℝ)+500*D ≤ 500*k+179*a := by
    exact_mod_cast (show 1000*s+500*D ≤ 500*k+179*a by omega)
  linarith only [ht]

/-- At a depth from 56 to 60 percent of k, a block of 31 consecutive
lengths always hits the three-fifths schedule, even under convergence. -/
theorem forced_three_fifths :
    ∃ K : ℕ, ∀ k ≥ K, ∀ a : ℕ, 14*k ≤ 25*a → 5*a ≤ 3*k →
      ∃ j ∈ Icc k (k+30), AtCount a j (3*j/5) := by
  obtain ⟨κ,hκ,_,he⟩ := root_exists
  have h₁ : 1 < κ := by linarith
  obtain ⟨D,hD⟩ := unconditional_band h₁ he (b:=821/500)
    (by linarith [(root_bounds h₁ he).2])
  refine ⟨2500*(D+1),?_⟩
  intro k hk a ha hi
  apply follow (s:=fun j => 3*j/5) (P:=18) (fun i => by omega) _ (by omega) (by omega)
  apply hD a k _ (by omega) (by omega)
  have ht : 1000*((3*k/5:ℕ):ℝ)+500*D ≤ 500*k+179*a := by
    exact_mod_cast (show 1000*(3*k/5)+500*D ≤ 500*k+179*a by omega)
  linarith only [ht]

theorem moving_excess_iff :
    (∀ c A K : ℕ, ∃ k ≥ K, ∃ a ≥ A, 5*a ≤ 3*k ∧ c * excess a k < k) ↔ Conjecture := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨A,c,K,hK⟩ := uniform_excess hf
    obtain ⟨k,hk,a,ha,hi,hc⟩ := h c A K
    exact (hK k hk a ha hi).not_gt hc
  · intro h c A K
    obtain ⟨M,hM⟩ := (fixed_cut_iff (a:=A+1) (by omega)).mpr (fun x hx => h x hx.1)
    refine ⟨M+K+5*(A+1),by omega,A+1,by omega,by omega,?_⟩
    rw [hM _ (by omega),mul_zero]
    omega

end Collatz.Cut
