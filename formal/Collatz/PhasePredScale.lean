import Collatz.PhasePredList

/-!
# Ternary subintervals retain each endpoint law

The absolute error here is normalized by the size of the original
sample. The selector of endpoints is arbitrary, including a test of
whether the observed endpoint is transient.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean
open scoped Classical

noncomputable def selected (k : ℕ) (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (count (fun n => P (shortcut^[k] n)) N : ℝ)

private theorem selected_sum (k N : ℕ) (P : ℕ → Prop) :
    selected k P N = pathSum (N+1) k (fun y _ => flag P y) := by
  rw [selected,count_as_sum,pathSum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : 0 < n
  · simp [flag,hn,Bias.iter_pos hn k]
  have hz : shortcut^[k] 0 = 0 := IsFixedPt.iterate (show IsFixedPt shortcut 0 from rfl) k
  simp [flag,Nat.eq_zero_of_not_pos hn,hz]

private theorem selected_scale {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ M ≤ N, ∀ P : ℕ → Prop,
    |selected k P (M/3) - (1/3)*selected k P M| ≤ ε*N := by
  obtain ⟨L,hL⟩ := path_shift he
  obtain ⟨R,hR⟩ := exists_nat_gt (((L:ℝ)+3)/ε)
  refine ⟨L+R,?_⟩
  intro N hN k hk M hM P
  have h₀ := (div_lt_iff₀ he).mp (hR.trans_le (Nat.cast_le.mpr (show R ≤ N by omega)))
  by_cases h : L ≤ M
  · have hu := abs_le.mp (hL M h k (by omega) (fun y _ => flag P y)
      (fun y _ => flag_bound P y))
    have hh : 0 ≤ pathSum (M/3+1) k (fun y _ => flag P y) -
        pathSum ((M+1)/3) k (fun y _ => flag P y) ∧
        pathSum (M/3+1) k (fun y _ => flag P y) -
        pathSum ((M+1)/3) k (fun y _ => flag P y) ≤ 1 := by
      rcases show M/3+1 = (M+1)/3 ∨ (M+1)/3 = M/3 by omega with heq|heq
      · simp [heq]
      rw [heq,pathSum,pathSum,sum_range_succ,add_sub_cancel_left]
      exact flag_bound _ _
    have hl := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) he.le
    unfold Raised at hu
    rw [selected_sum,selected_sum,abs_le]
    constructor <;> linarith only [h₀,hu.1,hu.2,hh.1,hh.2,hl,Nat.cast_nonneg (α := ℝ) L]
  have hb (x : ℕ) (hx : x ≤ M) : selected k P x ∈ Set.Icc (0:ℝ) L :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((Collatz.count_le _ _).trans (hx.trans (by omega)))⟩
  have hh := hb M le_rfl
  have ht := hb (M/3) (Nat.div_le_self M _)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2,h₀]

theorem selected_powers {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ P : ℕ → Prop, ∀ p : ℕ,
    |selected k P (N/3^p) - (1/3)^p * selected k P N| ≤ ε*N := by
  obtain ⟨K,hK⟩ := selected_scale (half_pos he)
  refine ⟨K,?_⟩
  intro N hN k hk P p
  induction p with
  | zero => simp; positivity
  | succ p ih =>
    have hu := abs_le.mp (hK N hN k hk _ (Nat.div_le_self N (3^p)) P)
    rw [pow_succ,← Nat.div_div_eq_div_mul,pow_succ,abs_le]
    rw [abs_le] at ih
    constructor <;> linarith only [hu.1,hu.2,ih.1,ih.2,mul_nonneg he.le
      (Nat.cast_nonneg N)]

theorem shell_success {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ P : ℕ → Prop, ∀ p : ℕ,
    ∀ A : ℕ → Finset ℕ,
    (∀ n : ℕ, 0 < n → n ≤ N → N < 3^p * n → P (shortcut^[k] n) → Predicted k A n) →
    listCap p * (selected k P N / N) - ε ≤ accuracy N k A := by
  obtain ⟨K,hK⟩ := selected_powers he
  refine ⟨K+1,?_⟩
  intro N hN k hk P p A ha
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs := (abs_le.mp (hK N (by omega) k (by omega) P p)).2
  have hc : selected k P N ≤ (count (Predicted k A) N : ℝ) + selected k P (N/3^p) := by
    unfold selected
    rw [← Nat.cast_add,Nat.cast_le]
    refine le_trans (card_le_card ?_) (card_union_le (anchors (Predicted k A) N)
      (anchors (fun n => P (shortcut^[k] n)) (N/3^p)))
    intro n hu
    obtain ⟨hx,hy,hp⟩ := mem_anchors.mp hu
    rw [mem_union]
    by_cases ht : N < 3^p*n
    · exact .inl (mem_anchors.mpr ⟨hx,hy,ha n hx hy ht hp⟩)
    exact .inr (mem_anchors.mpr ⟨hx,(Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm];exact le_of_not_gt ht),hp⟩)
  rw [accuracy,listCap,← mul_div_assoc,le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [hs,hc]

end Collatz.Phase
