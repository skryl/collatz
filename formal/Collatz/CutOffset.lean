import Collatz.CutLaunch
import Collatz.CarryExactLimit
import Collatz.CarryUniform

/-!
# Uniformly bounded inverse offsets at every cost above the entropy slope
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

open Carry

/-- Decode an exact inverse word as a shortcut path, including its odd count. -/
theorem word_path {w : List ℕ} {x y : ℕ} (hw : Positive w)
    (hc : 2 ^ w.sum * x = 3 ^ w.length * y + code w) :
    shortcut^[w.sum] y = x ∧ oddInputs w.sum y = w.length := by
  induction w generalizing x with
  | nil =>
    simp only [List.sum_nil, List.length_nil, pow_zero, one_mul, code_nil, add_zero] at hc
    simp [oddInputs,hc]
  | cons e w ih =>
    obtain ⟨he,hw⟩ := positive_cons.mp hw
    rw [code_cons, List.sum_cons, List.length_cons, pow_add, pow_succ',
      show 2^e * 2^w.sum * x = 2^w.sum * (2^e*x) by ring,
      show 3 * 3^w.length*y + (2^w.sum + 3 * code w) =
        3 * (3^w.length*y + code w) + 2^w.sum by ring] at hc
    have h₀ : 2^e*x ≡ 1 [MOD 3] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((show Nat.Coprime 3 2 by decide).pow_right w.sum).gcd_eq_one)
      rw [hc]
      simp [Nat.ModEq]
    let z := 2^e*x / 3
    have hz : 2^e*x = 3*z+1 := by unfold Nat.ModEq at h₀; unfold z; omega
    have hr : 2^w.sum*z = 3^w.length*y + code w := by
      rw [hz, show 2^w.sum*(3*z+1) = 3*(2^w.sum*z)+2^w.sum by ring] at hc
      omega
    obtain ⟨ht,ho⟩ := ih hw hr
    have hs := gap_step he hz
    constructor
    · rw [List.sum_cons,iterate_add_apply,ht,hs.1]
    · rw [List.sum_cons, Nat.add_comm, oddInputs_add_steps,ht,ho,hs.2,List.length_cons]

/-- One block is cheaper than the specified budget and discounts every
offset from the rest of the word by a factor of at least two. -/
theorem cheap_block {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hb : κ < b) :
    ∃ n s : ℕ, 2 ≤ n ∧ (s:ℝ) ≤ b*n ∧ 2*3^n ≤ 2^s ∧ ExactAbove n s 1 := by
  have ht := (worst_limit hκ he).add
    (tendsto_const_nhds.div_atTop (a := (19:ℝ)) tendsto_natCast_atTop_atTop)
  rw [add_zero] at ht
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop (2:ℕ)).and (ht.eventually_lt_const hb)).exists
  have hn' : 0 < n := by omega
  refine ⟨n,worst n+19,hn,?_,?_,exact_above hn (by decide) (by norm_num)⟩
  · rw [← add_div, div_lt_iff₀ (Nat.cast_pos.mpr hn')] at h
    push_cast
    exact h.le
  have hk := (root_bounds hκ he).1.trans (worst_strict hn' hκ he)
  have hi := (lt_div_iff₀ (Nat.cast_pos.mpr hn')).mp hk
  have hi' : 8*n ≤ 5*worst n := by
    exact_mod_cast (show 8*(n:ℝ) ≤ 5*(worst n:ℝ) by linarith only [hi, Nat.cast_nonneg (α:=ℝ) n])
  have hh : 3^n ≤ 2^worst n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n, Nat.mul_comm (worst n), pow_mul 3]
    exact (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) n).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hi')
  rw [Nat.add_comm, pow_add]
  exact Nat.mul_le_mul (by decide) hh

private theorem discounted {n s : ℕ} (hd : 2*3^n ≤ 2^s) (t : ℕ) :
    3^n*(2^t*(2*3^n)) + 2^t*(3^n*2^s) ≤ 2^(s+t)*(2*3^n) := by
  have hh := Nat.mul_le_mul_left (3^n*2^t) hd
  rw [pow_add]
  linarith only [hh]

theorem finish_word {b : ℝ} {n s : ℕ} (hb : 0 < b) (hn : 2 ≤ n)
    (hc : (s:ℝ) ≤ b*n) (hd : 2*3^n ≤ 2^s) (he : ExactAbove n s 1)
    (q : ℕ) {v : ℕ} (hv : v%3 ≠ 0) :
    ∃ t y : ℕ, (t:ℝ) ≤ b*q+4*n ∧ shortcut^[t] y = v ∧ oddInputs t y = q ∧
      2^t*v ≤ 3^q*y + 2^t*(2*3^n) := by
  induction q using Nat.strong_induction_on generalizing v with
  | h q ih =>
    by_cases hqn : q < n
    · obtain ⟨y,hy,ho⟩ := bounded_word (q:=q) (i:=4*q) hv le_rfl
      refine ⟨_,y,?_,hy,ho,?_⟩
      · push_cast
        linarith only [(Nat.cast_lt.mpr hqn : (q:ℝ) < n),mul_nonneg hb.le (Nat.cast_nonneg q)]
      have hl := Trace.endpoint_scaled (4*q) y
      rw [hy,ho,mul_add,mul_comm (3^q) (2^(4*q))] at hl
      apply hl.trans
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hqn.le).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hqn)
    obtain ⟨w,hw,hnw,hsw,z,hz,_,hcw⟩ := he v 1 hv (by decide) s le_rfl
    have hcw' := code_le w
    rw [hnw,hsw] at hcw'
    have hw' : shortcut^[s] z = v ∧ oddInputs s z = n := by
      rw [← hnw, ← hsw] at hcw ⊢
      exact word_path hw hcw
    obtain ⟨t,y,ht,hy,ho,hr⟩ := ih j (by omega) hz
    refine ⟨s+t,y,?_,?_,?_,?_⟩
    · push_cast
      linarith only [hc,ht]
    · rw [iterate_add_apply,hy,hw'.1]
    · rw [Nat.add_comm, oddInputs_add_steps,hy,ho,hw'.2,Nat.add_comm]
    calc
      2^(s+t)*v = 2^t*(2^s*v) := by rw [pow_add]; ring
      _ = 3^n*(2^t*z)+2^t*code w := by rw [hcw]; ring
      _ ≤ 3^n*(3^j*y+2^t*(2*3^n))+2^t*(3^n*2^s) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hcw')
      _ = 3^(n+j)*y+(3^n*(2^t*(2*3^n))+2^t*(3^n*2^s)) := by rw [pow_add]; ring
      _ ≤ 3^(n+j)*y+2^(s+t)*(2*3^n) := Nat.add_le_add_left (discounted hd _) _

/-- Exact cost, prescribed odd count and uniformly bounded real correction. -/
def InverseBudget (b : ℝ) (C L : ℕ) : Prop :=
  ∀ {q i v : ℕ}, v%3 ≠ 0 → b*q+C ≤ (i:ℝ) →
    ∃ y : ℕ, shortcut^[i] y = v ∧ oddInputs i y = q ∧ 2^i*v ≤ 3^q*y + 2^i*L

theorem inverse_budget {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hb : κ < b) : ∃ C L, InverseBudget b C L := by
  obtain ⟨n,s,hn,hc,hd,hu⟩ := cheap_block hκ he hb
  refine ⟨4*n,2*3^n,?_⟩
  intro q i v hv hi
  push_cast at hi
  obtain ⟨t,y,ht,hy,ho,hr⟩ := finish_word (by linarith : 0 < b) hn hc hd hu q hv
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.mp (ht.trans hi))
  refine ⟨2^e*y,?_,?_,?_⟩
  · rw [iterate_add_apply,(coast y e).1,hy]
  · rw [Nat.add_comm,oddInputs_add_steps,(coast y e).1,(coast y e).2,ho,zero_add]
  · rw [pow_add]
    linarith only [Nat.mul_le_mul_left (2^e) hr]

end Collatz.Cut
