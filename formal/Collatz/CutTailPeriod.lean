import Collatz.CutTailPath

/-!
# Counting permitted binary times in complete periods
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

open Carry

def period (A : ℕ) := 2*3^A

theorem period_pos (A : ℕ) : 0 < period A := by unfold period; positivity

/-- The bounded binary unit theorem is surjective at the exact
cardinality, so its powers are distinct modulo the ternary modulus. -/
theorem binary_inj (A : ℕ) :
    Set.InjOn (fun e : ℕ => 2^e%3^(A+1)) ↑(Icc 1 (period A)) := by
  have hs : unitResidues A ⊆ (Icc 1 (period A)).image (fun e => 2^e%3^(A+1)) := by
    intro y hy
    obtain ⟨hl,hu⟩ := mem_filter.mp hy
    obtain ⟨e,hp,he,hm⟩ := binary_unit_offset A y 0 hu
    refine mem_image.mpr ⟨e,mem_Icc.mpr ⟨hp,he⟩,?_⟩
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hl)] using hm.symm
  apply card_image_iff.mp
  refine le_antisymm card_image_le (le_trans ?_ (card_le_card hs))
  rw [unitResidues_card,Nat.card_Icc,period]
  omega

theorem block_inj {A i j : ℕ} (hq : i/period A = j/period A)
    (h : 2^i ≡ 2^j [MOD 3^(A+1)]) : i = j := by
  let P := period A
  let b := P*(j/P)
  have hi : i = b+i%P := by unfold b; rw [← show i/P = j/P from hq,Nat.div_add_mod]
  have hj : j = b+j%P := (Nat.div_add_mod j P).symm
  have ht : 2^(i%P+1) ≡ 2^(j%P+1) [MOD 3^(A+1)] := by
    have h' := h.mul_right 2
    have hc : Nat.Coprime (3^(A+1)) (2^b) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rw [← pow_add,← pow_add,← Nat.add_assoc,← Nat.add_assoc,← hi,← hj,pow_succ,pow_succ]
    exact h'
  have hp := period_pos A
  have h₁ := Nat.mod_lt i hp
  have h₂ := Nat.mod_lt j hp
  have hr := binary_inj A (x₁:=i%P+1) (x₂:=j%P+1)
    (mem_Icc.mpr ⟨by omega,by unfold P; omega⟩) (mem_Icc.mpr ⟨by omega,by unfold P; omega⟩) ht
  omega

noncomputable def times (A x N : ℕ) :=
  (range N).filter fun j => (x+2^j)%3^(A+1) ∈ test A x

theorem times_bound (A x N : ℕ) :
    (times A x N).card ≤ (N/period A + 1) * (test A x).card := by
  rw [← card_range (N/period A + 1), ← card_product]
  apply card_le_card_of_injOn (fun j => (j/period A,(x+2^j)%3^(A+1)))
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_filter.mp hj
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hl).le)),hu⟩
  · intro i _ j _ he
    obtain ⟨hq,hr⟩ := Prod.mk.inj he
    exact block_inj hq (Nat.ModEq.add_left_cancel' x hr)

theorem test_bound {x : ℕ} (hx : 0 < x) (A : ℕ) :
    ((test A x).card : ℝ) ≤ period A * (675/(8*x+23:ℝ)^2) := by
  unfold test
  split
  · simp only [card_empty,Nat.cast_zero]
    positivity
  apply (Nat.cast_le.mpr (card_project _ _ _)).trans
  have hp : 0 ≤ child (x:ℝ) 1 := by
    have h : (1:ℝ) ≤ x := by exact_mod_cast hx
    unfold child
    rw [pow_one]
    linarith
  apply (roots_bound A hp).trans
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : (0:ℝ) ≤ 3^A)).trans
  rw [show 4*child x 1+9 = (8*x+23)/3 by unfold child; ring,period]
  push_cast
  rw [div_pow,div_div_eq_mul_div]
  apply le_of_eq
  ring

noncomputable def fee (N A x : ℕ) :=
  ((N:ℝ)+period A)*(675/(8*x+23:ℝ)^2)

noncomputable def budget (N A x : ℕ) :=
  ((N:ℝ)+period A)*(225/(4*(8*x+11:ℝ)))

theorem times_fee {x : ℕ} (hx : 0 < x) (A N : ℕ) :
    ((times A x N).card : ℝ) ≤ fee N A x := by
  have hu : ((N/period A+1:ℕ):ℝ)*period A ≤ (N:ℝ)+period A := by
    exact_mod_cast (show (N/period A+1)*period A ≤ N+period A by
      rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  apply (Nat.cast_le.mpr (times_bound A x N)).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (test_bound hx A) (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

private theorem fee_mono {x y : ℕ} (h : x ≤ y) (N A : ℕ) : fee N A y ≤ fee N A x := by
  unfold fee
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) _) _

private theorem budget_step (N A x : ℕ) :
    fee N A x + fee N A x + budget N A (x+3) ≤ budget N A x := by
  unfold fee budget
  rw [← mul_add,← mul_add,Nat.cast_add,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  field_simp
  nlinarith only [Nat.cast_nonneg (α:=ℝ) x]

theorem times_zero {x : ℕ} (h : x%3 = 2) (A N : ℕ) : times A x N = ∅ := by
  simp [times,test,h]

private theorem three {x : ℕ} (hx : 0 < x) (A N : ℕ) :
    ((times A x N).card : ℝ) + (times A (x+1) N).card + (times A (x+2) N).card
      + budget N A (x+3) ≤ budget N A x := by
  have h₀ := times_fee hx A N
  have h₁ := (times_fee (show 0 < x+1 by omega) A N).trans (fee_mono (show x ≤ x+1 by omega) _ _)
  have h₂ := (times_fee (show 0 < x+2 by omega) A N).trans (fee_mono (show x ≤ x+2 by omega) _ _)
  rcases (show x%3 = 2 ∨ (x+1)%3 = 2 ∨ (x+2)%3 = 2 by omega) with h|h|h <;>
    rw [times_zero h,card_empty,Nat.cast_zero] <;> linarith only [h₀,h₁,h₂,budget_step N A x]

theorem sum_bound {M : ℕ} (hM : 0 < M) (A N R : ℕ) :
    ∑ i ∈ range R, ((times A (M+i) N).card:ℝ) ≤ budget N A M := by
  have h (n : ℕ) : ∑ i ∈ range (3*n), ((times A (M+i) N).card:ℝ) +
      budget N A (M+3*n) ≤ budget N A M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,show 3*n+3 = (3*n+2)+1 by omega,sum_range_succ,sum_range_succ,
        sum_range_succ, ← Nat.add_assoc M, ← Nat.add_assoc M, ← Nat.add_assoc M]
      have ht := three (show 0 < M+3*n by omega) A N
      rw [show M+(3*n+2)+1 = M+3*n+3 by omega]
      linarith only [ih,ht]
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show R ≤ 3*R by omega))
    (fun i _ _ => Nat.cast_nonneg _)).trans ?_
  exact (le_add_of_nonneg_right (by unfold budget; positivity)).trans (h R)

end Collatz.Cut.Tail
