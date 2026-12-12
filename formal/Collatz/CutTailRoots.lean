import Collatz.CutTailScalar
import Collatz.CarryTypical

/-!
# A power-law upper bound on ternary roots with large inverse correction
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

/-- A legal inverse word of at most a gaps whose offset exceeds x.
At the final gap the new state may be a multiple of three. -/
inductive Large : ℕ → ℝ → ℕ → Prop
  | nil {a y : ℕ} {x : ℝ} (hx : x < 0) : Large a x y
  | step {a e y z : ℕ} {x : ℝ} (he : 0 < e)
      (hy : 2^e*y ≡ 3*z+1 [MOD 3^(a+1)]) (hz : Large a (child x e) z) :
      Large (a+1) x y

theorem Large.congr {a y w : ℕ} {x : ℝ} (h : Large a x y) (hm : w ≡ y [MOD 3^a]) :
    Large a x w := by
  cases h with
  | nil hx => exact .nil hx
  | step he hy hz => exact .step he ((hm.mul_left _).trans hy) hz

theorem unit_of_gap {a e y z : ℕ} (hy : 2^e*y ≡ 3*z+1 [MOD 3^(a+1)]) :
    y%3 ≠ 0 := by
  have hh := hy.of_dvd (dvd_pow_self 3 (by omega : a+1 ≠ 0))
  intro h
  have hh' : 2^e*y % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _)
  unfold Nat.ModEq at hh
  omega

theorem Large.unit {a y : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : Large a x y) :
    y%3 ≠ 0 := by
  cases h with
  | nil hn => exact (hx.not_gt hn).elim
  | step _ hy _ => exact unit_of_gap hy

noncomputable def roots (a : ℕ) (x : ℝ) :=
  (range (3^a)).filter fun y => Large a x y

theorem mem_roots {a y : ℕ} {x : ℝ} :
    y ∈ roots a x ↔ y < 3^a ∧ Large a x y := by simp [roots]

theorem Large.mem {a y : ℕ} {x : ℝ} (h : Large a x y) :
    y%3^a ∈ roots a x :=
  mem_roots.mpr ⟨Nat.mod_lt _ (by positivity),h.congr (Nat.mod_modEq _ _)⟩

private def parents (a e z : ℕ) :=
  (range (3^(a+1))).filter fun y => 2^e*y ≡ 3*z+1 [MOD 3^(a+1)]

noncomputable def project (a e : ℕ) (S : Finset ℕ) := S.biUnion (parents a e)

private theorem parent_unique (a e z : ℕ) : (parents a e z).card ≤ 1 := by
  rw [card_le_one]
  intro y hy w hw
  simp only [parents,mem_filter,mem_range] at hy hw
  have hc : Nat.Coprime (3^(a+1)) (2^e) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    (hy.2.trans hw.2.symm)).eq_of_lt_of_lt hy.1 hw.1

theorem card_project (a e : ℕ) (S : Finset ℕ) : (project a e S).card ≤ S.card := by
  calc
    _ ≤ ∑ z ∈ S, (parents a e z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ S, 1 := sum_le_sum (fun z _ => parent_unique _ _ z)
    _ = S.card := by simp

theorem project_mem {a e y z : ℕ} {x : ℝ}
    (hy : 2^e*y ≡ 3*z+1 [MOD 3^(a+1)]) (hz : Large a x z) :
    y%3^(a+1) ∈ project a e (roots a x) := by
  refine mem_biUnion.mpr ⟨_,hz.mem,mem_filter.mpr ⟨mem_range.mpr
    (Nat.mod_lt _ (by positivity)),?_⟩⟩
  have hu : 3*(z%3^a) ≡ 3*z [MOD 3^(a+1)] := by
    rw [pow_succ']
    exact (Nat.mod_modEq _ _).mul_left' 3
  exact ((Nat.mod_modEq _ _).mul_left (2^e)).trans (hy.trans (hu.add_right 1).symm)

/-- An unbounded set of possible first gaps reduces to a finite sum:
choose one witness per residue before taking the maximum. -/
theorem count_step {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    ∃ m : ℕ, (roots (a+1) x).card ≤
      ∑ i ∈ range m, (roots a (child x (i+1))).card := by
  let W := fun i => project a (i+1) (roots a (child x (i+1)))
  have hh (y : ℕ) : ∃ i, y ∈ roots (a+1) x → y ∈ W i := by
    by_cases h : y ∈ roots (a+1) x
    · obtain ⟨hl,hy⟩ := mem_roots.mp h
      cases hy with
      | nil hn => exact (hx.not_gt hn).elim
      | @step _ e _ z _ he ht hz =>
        cases e with
        | zero => omega
        | succ i =>
          have hm := project_mem ht hz
          rw [Nat.mod_eq_of_lt hl] at hm
          exact ⟨i,fun _ => hm⟩
    exact ⟨0,fun hy => (h hy).elim⟩
  choose f hf using hh
  let m := (roots (a+1) x).sup f + 1
  have hu : roots (a+1) x ⊆ (range m).biUnion W := by
    intro y hy
    exact mem_biUnion.mpr ⟨f y,mem_range.mpr (Nat.lt_succ_of_le (le_sup hy)), hf y hy⟩
  exact ⟨m,((card_le_card hu).trans card_biUnion_le).trans
    (sum_le_sum (fun i _ => card_project _ _ _))⟩

theorem roots_bound (a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((roots a x).card : ℝ) ≤ 3^a * price x := by
  induction a generalizing x with
  | zero =>
    have hh : roots 0 x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      cases (mem_roots.mp hy).2 with
      | nil hn => exact hx.not_gt hn
    rw [hh, card_empty, Nat.cast_zero, pow_zero, one_mul]
    exact price_nonneg _
  | succ a ih =>
    rcases le_total x (3/2) with h|h
    · have hu : roots (a+1) x ⊆ Carry.unitResidues a := by
        intro y hy
        obtain ⟨hl,hh⟩ := mem_roots.mp hy
        exact mem_filter.mpr ⟨mem_range.mpr hl,hh.unit hx⟩
      apply (Nat.cast_le.mpr (card_le_card hu)).trans
      rw [Carry.unitResidues_card,price_cap hx h,pow_succ]
      push_cast
      exact le_of_eq (by ring)
    obtain ⟨m,hm⟩ := count_step hx a
    apply (Nat.cast_le.mpr hm).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ i ∈ range m, (3:ℝ)^a * price (child x (i+1)) := by
        refine sum_le_sum (fun i _ => ih ?_)
        have hh := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=i+1)
        unfold child
        nlinarith
      _ = (3:ℝ)^(a+1) * (∑ i ∈ range m, price (child x (i+1))/3) := by
        rw [pow_succ,mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scalar h m) (by positivity)

end Collatz.Cut.Tail
