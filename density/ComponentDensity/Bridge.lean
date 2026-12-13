import Collatz
import CollatzPosDens.Definitions
import Mathlib.Tactic.Linarith

/-!
# Connecting the endpoint estimate to the three-node model

This module handles the change of notation, integer counting and the
selection of unit targets. The upstream theorem itself is applied in
ComponentDensity/Input.lean. All ordinary step counts use the unaccelerated map.
-/
namespace Collatz

open Finset
open scoped Classical

noncomputable def allowance (t n : ℕ) : ℕ :=
  ⌊(10.46 : ℝ) * Real.log ((n : ℝ) / (t : ℝ))⌋₊

def LogHit (t n : ℕ) : Prop := ∃ i, i ≤ allowance t n ∧ steps i n = t

theorem LogHit.reaches {t n : ℕ} (h : LogHit t n) : Reaches n t := by
  obtain ⟨_,_,he⟩ := h
  exact Reaches.of_eq he

theorem allowance_mono {t x y : ℕ} (ht : 0<t) (hx : 0<x) (h : x≤y) :
    allowance t x ≤ allowance t y := by
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤10.46)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  exact Real.log_le_log (div_pos (by exact_mod_cast hx) ht')
    (div_le_div_of_nonneg_right (by exact_mod_cast h) ht'.le)

theorem iterate_eq_steps (i x : ℕ) : collatz^[i] x = steps i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,steps]
    rfl

theorem odd_fast_count (t X : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → Odd n ∧ ReachWithin collatz t n (allowance t n)) :
    #{n ∈ range X | P n} ≤ tally (fun n => n%2=1 ∧ LogHit t n) 0 X := by
  let s := (range X).filter P
  change s.card ≤ _
  rw [← s.length_toList]
  apply list_le_tally s.nodup_toList
  intro n hn
  obtain ⟨hl,hp⟩ := mem_filter.mp (mem_toList.mp hn)
  obtain ⟨ho,i,hi,he⟩ := h n hp
  rw [iterate_eq_steps] at he
  exact ⟨Nat.zero_le _,by simpa using mem_range.mp hl,Nat.odd_iff.mp ho,i,hi,he⟩

/-- Keep the tower in the density constant symbolic. -/
private theorem reciprocal_pos {t : ℕ} (ht : 0<t) (a : ℕ) :
    0 < 1 / ((t : ℝ) ^ (25 / 11 : ℝ) * 2 ^ a) :=
  one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast ht) _)
    (pow_pos (by norm_num) _))

theorem endpoint_constant_pos {t : ℕ} (ht : 0<t) : 0 < collatzDensityDep t :=
  reciprocal_pos ht _

theorem lower_of_floor {P : ℕ → Prop} {c : ℝ} (hc : 0<c)
    (h : ∀ X : ℕ, ⌊c * X⌋₊ ≤ tally P 0 X) : LowerDensity P := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2/c)
  have hdc : 2 < (d : ℝ)*c := (div_lt_iff₀ hc).mp hd
  have hd' : 0<d := by
    by_contra! hn
    have hz : d=0 := by omega
    norm_num [hz] at hdc
  refine ⟨d,d,hd',?_⟩
  intro X hx
  have hbound : c*X < (tally P 0 X : ℝ)+1 :=
    (Nat.lt_floor_add_one (c*X)).trans_le (by exact_mod_cast Nat.add_le_add_right (h X) 1)
  have h₁ := mul_le_mul_of_nonneg_right hdc.le (Nat.cast_nonneg (α := ℝ) X)
  have h₂ := mul_le_mul_of_nonneg_left hbound.le (Nat.cast_nonneg (α := ℝ) d)
  have h₃ : (d : ℝ) ≤ X := by exact_mod_cast hx
  rw [mul_assoc] at h₁
  rw [mul_add,mul_one] at h₂
  have h₄ : (X : ℝ) ≤ d * (tally P 0 X : ℝ) := by linarith only [h₁,h₂,h₃]
  exact_mod_cast h₄

private theorem odd_fast_step {t n : ℕ} (ht : 0<t) (hn : t<n) (ho : n%2=1)
    (h : LogHit t n) : LogHit t (3*n+1) := by
  obtain ⟨j,hj,he⟩ := h
  cases j with
  | zero => change n=t at he; omega
  | succ j =>
    have hl := allowance_mono ht (by omega : 0<n) (by omega : n≤3*n+1)
    refine ⟨j,by omega,?_⟩
    rw [← show step n = 3*n+1 by simp [step,ho],step_steps]
    exact he

/-- The map n ↦ 3n+1 is injective, lands in units modulo three, and
removes the first ordinary step. Exclude n=t before applying it. -/
theorem unit_targets {t : ℕ} (ht : 0<t)
    (h : LowerDensity (fun n => n%2=1 ∧ LogHit t n)) :
    Annular (fun z => z%3≠0 ∧ LogHit t z) := by
  obtain ⟨R,_,H⟩ := h.annular
  refine ⟨3*R*(t+1)+1,by omega,?_⟩
  intro L hL
  obtain ⟨xs,hn,hl,hxs⟩ := H (L+t) (by omega)
  refine ⟨xs.map (fun n => 3*n+1),map_distinct hn (by intro i _ j _ he; omega),
    by rw [List.length_map]; omega,?_⟩
  intro z hz
  obtain ⟨n,hmem,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hlo,hhi,ho,hf⟩ := hxs n hmem
  have hsize : n ≤ R*((t+1)*L) := Nat.le_trans hhi (Nat.mul_le_mul_left _ (by
    rw [Nat.succ_mul]; have := Nat.le_mul_of_pos_right t hL; omega))
  rw [Nat.succ_mul (3*R*(t+1)) L, Nat.mul_assoc (3*R), Nat.mul_assoc 3 R]
  exact ⟨by omega,by omega,by omega,odd_fast_step ht (by omega) ho hf⟩

end Collatz
