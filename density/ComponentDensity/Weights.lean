import ComponentDensity.Harmonic
import Collatz.WeightedCriterion

/-!
# A weighted harmonic series on individual labels

The index b(n) is the least b with n < 2^(4^b). Each n in the
exceptional set gets weight tilt(b(n)) / (2^b(n) (n+1)). The use
of discrete logarithms makes the first few terms well defined.
-/
namespace Collatz

open Finset
open scoped Classical

def weightCut (b : ℕ) := 2^(4^b)
def highCut (b : ℕ) := 2^(extent b)

theorem weightCut_mono {i j : ℕ} (h : i≤j) : weightCut i≤weightCut j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem below_cut (n : ℕ) : n<weightCut n := by
  have h : n<4^n := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  exact h.trans Nat.lt_two_pow_self

theorem highCut_between (b : ℕ) : weightCut b≤highCut b ∧ highCut b≤weightCut (b+4) := by
  have h : 2^b*2^b=4^b := by rw [← Nat.mul_pow]
  unfold highCut weightCut extent
  rw [h,Nat.pow_add 4 b]
  have := Nat.pow_pos (n := b) (by decide : 0<4)
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega)⟩

noncomputable def sizeBin (n : ℕ) := Nat.find (show ∃ b, n<weightCut b from ⟨n,below_cut n⟩)

theorem sizeBin_lt (n : ℕ) : n<weightCut (sizeBin n) := Nat.find_spec (p := fun b => n<weightCut b) _

theorem sizeBin_le {n b : ℕ} : sizeBin n≤b ↔ n<weightCut b :=
  ⟨fun h => (sizeBin_lt _).trans_le (weightCut_mono h),fun h => Nat.find_min' _ h⟩

noncomputable def unitWeight (b : ℕ) : ℝ := tilt b / (2:ℝ)^b
noncomputable def weightedReciprocal (E : ℕ → Prop) (n : ℕ) :=
  unitWeight (sizeBin n) * reciprocal E n

theorem unitWeight_pos (b : ℕ) : 0<unitWeight b :=
  div_pos (by exact_mod_cast tilt_pos b) (by positivity)

theorem weighted_nonneg (E : ℕ → Prop) (n : ℕ) : 0≤weightedReciprocal E n :=
  mul_nonneg (unitWeight_pos _).le (reciprocal_nonneg _ _)

theorem tilt_grow (i : ℕ) : tilt i≤tilt (i+1) ∧ 2*tilt (i+1)≤3*tilt i := by
  have hl : i.log2≤(i+1).log2 := by
    by_cases h : i=0
    · subst i;decide
    exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le h).trans (by omega))
  have hu : (i+1).log2 ≤ i.log2+1 := by
    have e : i+1 ≤ 2^(i.log2+1) := Nat.lt_log2_self
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.log2_self_le (by omega : i+1≠0)).trans e)
  let x := Nat.sqrt (2*(i.log2+1))
  have hx : 1≤x := (Nat.le_sqrt).mpr (by omega)
  have e : Nat.sqrt (2*((i+1).log2+1)) ≤ x+1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    have h : 2*(i.log2+1)<(x+1)*(x+1) := Nat.lt_succ_sqrt _
    rw [show (x+1).succ*(x+1).succ=(x+1)*(x+1)+2*x+3 by grind]
    omega
  have h : x≤Nat.sqrt (2*((i+1).log2+1)) := Nat.sqrt_le_sqrt (by omega)
  unfold tilt
  unfold x at *
  omega

theorem unitWeight_step (i : ℕ) :
    unitWeight i ≤ 2*unitWeight (i+1) ∧ 4*unitWeight (i+1) ≤ 3*unitWeight i := by
  have h₁ : (tilt i:ℝ)≤tilt (i+1) := by exact_mod_cast (tilt_grow i).1
  have h₂ : 2*(tilt (i+1):ℝ)≤3*tilt i := by exact_mod_cast (tilt_grow i).2
  unfold unitWeight
  rw [pow_succ]
  constructor <;> field_simp <;> linarith

theorem unitWeight_mono {i j : ℕ} (h : i≤j) : unitWeight j≤unitWeight i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => linarith only [ih,(unitWeight_step j).2,unitWeight_pos j]

theorem unitWeight_four (i : ℕ) : unitWeight i≤16*unitWeight (i+4) := by
  linarith only [(unitWeight_step i).1,(unitWeight_step (i+1)).1,
    (unitWeight_step (i+2)).1,(unitWeight_step (i+3)).1]

theorem unitWeight_sum (b d : ℕ) :
    (∑ i ∈ range d, unitWeight (b+i)) ≤ 4*unitWeight b-4*unitWeight (b+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    linarith only [ih,(unitWeight_step (b+d)).2]

end Collatz
