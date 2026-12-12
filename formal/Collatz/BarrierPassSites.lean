import Collatz.BarrierPassCover

/-!
# Counting first hits on a prescribed set

Until first crossing at rank R all iterates are above the threshold.
Transport the reconstruction data over 25 consecutive blocks of at most
R−25 steps. This costs only an absolute factor in the final fiber width.
-/

namespace Collatz.Barrier

open Finset Collatz.Descent
open scoped Classical

private theorem track {R n : ℕ} (hR : 10000000 ≤ R) (b : ℕ) (hb : b ≤ 25)
    {i : ℕ} (hi : i ≤ b*(R-25)) (hp : ∀ j < i, 2^R < shortcut^[j] n) :
    ∃ s, Near (R-b) n i (shortcut^[i] n) s := by
  induction b generalizing i with
  | zero =>
    rw [zero_mul] at hi
    rw [show i = 0 by omega]
    exact ⟨0,by simp [Near]⟩
  | succ b ih =>
    rw [Nat.succ_mul] at hi
    let t := i - (R-25)
    let u := i-t
    obtain ⟨s,hs⟩ := ih (by omega) (i := t) (by omega) (fun j hj => hp j (by omega))
    obtain ⟨s',hs'⟩ := near_advance_wide (p := R-b.succ) (j := u)
      (by omega) (by omega) (by omega) hs (by omega)
      (fun j hj => by
        rw [← Function.iterate_add_apply]
        exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : R-b.succ ≤ R)).trans_lt
          (hp (j+t) (by omega)))
    rw [show t+u=i by omega,← Function.iterate_add_apply,show u+t=i by omega] at hs'
    exact ⟨s',hs'⟩

noncomputable def sites (R Q : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Ioc R Q).biUnion fun r =>
    (range (24*R+1)).biUnion fun i =>
      A.biUnion (fiber r (R-25) i)

noncomputable def pool (R Q : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A ∪ sites R Q A ∪ lowerBad R Q

theorem pool_mem {R Q n : ℕ} (hR : 10000000 ≤ R)
    (hn : n ∈ Icc 1 (2^Q)) {A : Finset ℕ} (h : Rejected R A (24*R) n) :
    n ∈ pool R Q A := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rcases rejected_iff.mp h with h | ⟨i,hi,hf,ha⟩
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,h⟩)
  apply mem_union_left
  by_cases hz : i = 0
  · subst i
    exact mem_union_left _ ha
  have he : ∃ r : ℕ, n ≤ 2^r := ⟨Q,hu⟩
  let r := Nat.find he
  have hr : r ≤ Q := Nat.find_min' he hu
  have hb : n ≤ 2^r := Nat.find_spec he
  have ho : R < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((hf.2 0 (by omega)).trans_le hb)
  have hx : n ∈ octave r := mem_Ioc.mpr
    ⟨lt_of_not_ge (Nat.find_min he (by change r-1<r;omega)),hb⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨ho,hr⟩,
    mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨_,ha,mem_filter.mpr ⟨hx,track hR 25 le_rfl (by omega) hf.2⟩⟩⟩⟩)

private theorem sites_card {R Q : ℕ} (hR : 10000000 ≤ R)
    (hr : R ≤ Q) (hQ : Q ≤ liftRank R) (A : Finset ℕ) :
    (A ∪ sites R Q A).card ≤ 10^11 * (R+1)^4 * 2^(Q-R) * A.card := by
  have hh : (sites R Q A).card ≤ (Ioc R Q).card *
      ((range (24*R+1)).card * (A.card * (16 * (R-25+1) * 2^(Q-(R-25))))) := by
    refine card_biUnion_le_card_mul _ _ _ fun r hw =>
      card_biUnion_le_card_mul _ _ _ fun t _ =>
        card_biUnion_le_card_mul _ _ _ fun v _ => ?_
    obtain ⟨hv,hu⟩ := mem_Ioc.mp hw
    apply (fiber_card (q := R-25) (by omega) (show R-25 ≤ r by omega) t v).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [card_range,Nat.card_Ioc,show Q-(R-25)=Q-R+25 by omega,pow_add] at hh
  unfold liftRank at hQ
  apply ((card_union_le _ _).trans (Nat.add_le_add_left hh _)).trans
  have h₁ : 0 < (R+1)^4 * 2^(Q-R) := by positivity
  have h₂ : Q-R ≤ 2*(R+1) := by omega
  have h₃ : 24*R+1 ≤ 24*(R+1) := by omega
  have h₄ : R-25+1 ≤ R+1 := by omega
  apply le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ h₁)
    (show _ ≤ 2*(R+1) * (24*(R+1) * (A.card * (16*(R+1)*(2^(Q-R)*2^25)))) by gcongr))
  rw [show 10^11 * (R+1)^4 * 2^(Q-R) * A.card =
      (R+1)^4 * 2^(Q-R) * A.card +
      (10^11-1) * (R+1)^4 * 2^(Q-R) * A.card by norm_num;ring]
  apply Nat.add_le_add_left
  calc
    _ = (768 * 2^25) * (R+1)^3 * 2^(Q-R) * A.card := by ring
    _ ≤ _ := by gcongr <;> norm_num

noncomputable def cost (R : ℕ) (A : Finset ℕ) : ℝ :=
  (9658895/10000000:ℝ)^R + A.card / (2:ℝ)^R

theorem pool_card (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q : ℕ, R ≤ Q → Q ≤ liftRank R →
      ∀ A : Finset ℕ, ((pool R Q A).card : ℝ) ≤ K * (R+1:ℝ)^4 * 2^Q * cost R A := by
  obtain ⟨K,hK,hb⟩ := lowerBad_card h
  refine ⟨10^11+K,by positivity,?_⟩
  intro R hR Q hr hQ A
  have hc := Nat.cast_le (α := ℝ) |>.mpr (sites_card hR hr hQ A)
  push_cast at hc
  unfold pool cost
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add, mul_add _ ((9658895/10000000:ℝ)^R),add_comm]
  apply add_le_add
  · apply (hb R hR Q hQ).trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  apply hc.trans
  have he : (2:ℝ)^(Q-R) = 2^Q/2^R := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hr]
  rw [he]
  calc
    _ = (10:ℝ)^11 * (R+1:ℝ)^4 * 2^Q * (A.card / (2:ℝ)^R) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hK.le

end Collatz.Barrier
