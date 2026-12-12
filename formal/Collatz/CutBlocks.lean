import Collatz.CutLabels

/-!
# A residue obstruction to consecutive first crossings
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

/-- Step i+1 has q+1 odd inputs so far, at the rational cut b/a.
The interval for the endpoint u has length 1/2. -/
structure Crossing (k a b : ℕ) (p : ℕ × ℕ) (i q u : ℕ) : Prop where
  residue : u%3 = 2
  higher : 0 < q → u%9 ≠ 5
  lower : b * 3^(q+1) ≤ a * 2^(i+1) * u
  upper : a * 2^(i+1) * u < b * 3^(q+1) + a*2^i
  final : p = (shortcut^[k-(i+1)] u, q+1 + oddInputs (k-(i+1)) u)

variable {k a b i j q u v r : ℕ} {p p' : ℕ × ℕ}

theorem odd_endpoint {x : ℕ} (ho : x%2 = 1) : shortcut x % 3 = 2 := by
  rw [shortcut,ite_eq_right (by omega : ¬ x%2 = 0)]
  omega

private theorem next_le {n d v w : ℕ} (hl : n ≤ d*v) (hu : d*w < n+d) : w ≤ v := by
  have h : d*w < d*(v+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)

theorem Crossing.relax (h : Crossing k a b p i q u) :
    a * 2^(i+1) * u < b * 3^(q+1) + a*2^(i+1) := by
  have hs : a*2^(i+1) = a*2^i*2 := by rw [pow_succ, ← mul_assoc]
  have := h.upper
  omega

theorem Crossing.unique (h : Crossing k a b p i q u) (h' : Crossing k a b p' i q v) :
    p = p' := by
  have eq := le_antisymm (next_le h'.lower h.relax) (next_le h.lower h'.relax)
  rw [h.final, h'.final,eq]

theorem Crossing.separated (h : Crossing k a b p i q u)
    (h' : Crossing k a b p' (i+1) q v) : False := by
  have hl := h'.lower
  have hu := h'.upper
  have he : a*2^(i+1+1)*v = a*2^(i+1)*(2*v) := by rw [pow_succ _ (i+1)]; ring
  rw [he] at hl hu
  have eq := le_antisymm (next_le hl h.relax) (next_le h.lower hu)
  have h₁ := h.residue
  have h₂ := h'.residue
  omega

theorem Crossing.same (h : Crossing k a b p i q u)
    (h' : Crossing k a b p' j q v) (hi : i ≤ j+1) (hj : j ≤ i+1) : p = p' := by
  rcases lt_trichotomy i j with he|he|he
  · rw [show j = i+1 by omega] at h'
    exact (h.separated h').elim
  · subst j
    exact h.unique h'
  · rw [show i = j+1 by omega] at h
    exact (h'.separated h).elim

theorem unit_after_odd (x i : ℕ) (hq : 0 < oddInputs i x) : (shortcut^[i] x)%3 ≠ 0 := by
  induction i with
  | zero => simp [oddInputs] at hq
  | succ i ih =>
    rw [count_succ] at hq
    rw [iterate_succ_apply']
    by_cases ho : shortcut^[i] x % 2 = 1
    · rw [odd_endpoint ho]; decide
    rw [shortcut,ite_eq_left (by omega : shortcut^[i] x % 2 = 0)]
    have := ih (by omega)
    omega

theorem second_odd {i x : ℕ} (ho : shortcut^[i] x % 2 = 1)
    (hq : 0 < oddInputs i x) : shortcut^[i+1] x % 9 ≠ 5 := by
  have := unit_after_odd x i hq
  rw [iterate_succ_apply', shortcut, ite_eq_right (by omega : ¬ shortcut^[i] x % 2 = 0)]
  omega

theorem all_odd {x n : ℕ} (h : oddInputs n x = n) :
    2^n*(shortcut^[n] x+1) = 3^n*(x+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_succ] at h
    have := count_bound n x
    have ho : shortcut^[n] x % 2 = 1 := by omega
    have he : 2*(shortcut (shortcut^[n] x)+1) = 3*(shortcut^[n] x+1) := by
      rw [shortcut, ite_eq_right (by omega : ¬ shortcut^[n] x % 2 = 0)]
      omega
    rw [pow_succ 2 n,iterate_succ_apply',mul_assoc,he,mul_left_comm,ih (by omega)]
    ring

private theorem strict_count {x : ℕ} (hx : x < r) (hi : shortcut^[i] x % 2 = 1)
    (hl : r * 3^(oddInputs i x + 1) ≤ 1*2^(i+1)*shortcut^[i+1] x) :
    oddInputs i x < i := by
  have := count_bound i x
  by_contra! hu
  have hc : oddInputs (i+1) x = i+1 := by rw [count_succ]; omega
  have he := all_odd hc
  rw [show oddInputs i x = i by omega, one_mul, mul_comm r] at hl
  have h₁ := Nat.mul_le_mul_left (3^(i+1)) (show x+1 ≤ r from hx)
  rw [mul_add,mul_one] at he
  have h₂ := Nat.two_pow_pos (i+1)
  omega

/-- Each label admits a crossing at the indicated integer cut. -/
theorem share_crossing (hp : p ∈ shared k r) :
    ∃ i q u, i < k ∧ q < i ∧ Crossing k 1 r p i q u := by
  obtain ⟨⟨x,hx,rfl⟩,y,hy,_,he⟩ := mem_shared.mp hp
  have hk : r * 3^oddInputs k x ≤ 1 * 2^k * shortcut^[k] x := by
    simp only [label, Prod.mk.injEq] at he
    rw [← he.1, ← he.2, one_mul, mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ hy) (Digit.homogeneous_le _ _)
  obtain ⟨i,hi,ho,hb,hc⟩ := first_cross (x := x) (by simpa only [one_mul]) hk
  rw [count_succ,ho] at hb hc
  refine ⟨i,_,_,hi,strict_count hx ho hb,?_,second_odd ho,hb,hc,?_⟩
  · rw [iterate_succ_apply']
    exact odd_endpoint ho
  rw [label_add hi x,count_succ,ho]

theorem Crossing.window (h : Crossing k a b p i q u) :
    b*3^(q+1) ≤ a*2^i*(2*u) ∧ a*2^i*(2*u) < b*3^(q+1) + a*2^i := by
  rw [show a*2^i*(2*u) = a*2^(i+1)*u by rw [pow_succ]; ring]
  exact ⟨h.lower,h.upper⟩

private theorem triple_band {d n w : ℕ}
    (h : n ≤ d*(2*u) ∧ d*(2*u) < n+d)
    (hl : n*3 ≤ d*(2*w)) (hu : d*(2*w) < n*3 + d*2) :
    w ≤ 3*u ∧ 3*u ≤ w+1 := by
  have h₁ : d*2*w < d*2*(3*u+1) := by
    linarith only [hu,h.1]
  have h₂ : d*2*(3*u) < d*2*(w+2) := by
    linarith only [hl,h.2,Nat.zero_le d]
  have := Nat.lt_of_mul_lt_mul_left h₁
  have := Nat.lt_of_mul_lt_mul_left h₂
  omega

theorem Crossing.vertical (h : Crossing k a b p i q u)
    (h' : Crossing k a b p' i (q+1) v) : False := by
  obtain ⟨hl,hu⟩ := h'.window
  rw [pow_succ 3 (q+1), ← mul_assoc b] at hl hu
  have hb := triple_band h.window hl (by omega)
  have := h.residue
  have := h'.residue
  have := h'.higher (by omega)
  omega

theorem Crossing.diagonal (h : Crossing k a b p i q u)
    (h' : Crossing k a b p' (i+1) (q+1) v) : False := by
  obtain ⟨hl,hu⟩ := h'.window
  rw [pow_succ 3 (q+1), ← mul_assoc b, pow_succ 2 i, ← mul_assoc a (2^i),
    mul_assoc _ 2 (2*v)] at hl hu
  have hb := triple_band h.window hl hu
  have := h'.residue
  omega

end Collatz.Cut
