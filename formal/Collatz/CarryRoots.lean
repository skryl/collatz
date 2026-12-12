import Collatz.CarryLimit
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod

/-!
# Inverse words at positive integer roots

A legal word keeps every vertex prime to three. The binary gap in
each move is positive. The count through a prescribed budget uses
a recursion on ternary cylinders. The terminal class has two choices,
and each positive gap adds at most one class per child class.
-/

namespace Collatz.Carry

open Finset Filter
open scoped Classical Topology

/-- A budget of s halving steps for n inverse odd moves from x. -/
def Within : ℕ → ℕ → ℕ → Prop
  | 0, _, x => x % 3 ≠ 0
  | n + 1, s, x => ∃ e y : ℕ, 0 < e ∧ e ≤ s ∧ 2 ^ e * x = 3 * y + 1 ∧
      Within n (s - e) y

def Covers (n s : ℕ) : Prop := ∀ x : ℕ, x % 3 ≠ 0 → Within n s x

theorem cheap_step {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ e y : ℕ, 0 < e ∧ e ≤ 4 ∧ 2 ^ e * x = 3 * y + 1 ∧ y % 3 ≠ 0 := by
  have hmod := Nat.mod_mod_of_dvd x (show 3 ∣ 9 by decide)
  have hr : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
    omega
  rcases hr with h | h | h | h | h | h
  · exact ⟨2, 12 * (x/9) + 1, by decide, by decide, by norm_num; omega, by omega⟩
  · exact ⟨1, 6 * (x/9) + 1, by decide, by decide, by norm_num; omega, by omega⟩
  · exact ⟨2, 12 * (x/9) + 5, by decide, by decide, by norm_num; omega, by omega⟩
  · exact ⟨3, 24 * (x/9) + 13, by decide, by decide, by norm_num; omega, by omega⟩
  · exact ⟨4, 48 * (x/9) + 37, by decide, by decide, by norm_num; omega, by omega⟩
  · exact ⟨1, 6 * (x/9) + 5, by decide, by decide, by norm_num; omega, by omega⟩

private theorem covers_cheap (n : ℕ) : ∀ s : ℕ, 4 * n ≤ s → Covers n s := by
  induction n with
  | zero => exact fun _ _ _ hx => hx
  | succ n ih =>
    intro s hs x hx
    obtain ⟨e, y, he, h₄, hxy, hy⟩ := cheap_step hx
    exact ⟨e, y, he, by omega, hxy, ih (s - e) (by omega) y hy⟩

private theorem covers_some (n : ℕ) : ∃ s : ℕ, Covers n s :=
  ⟨4 * n, covers_cheap n _ le_rfl⟩

/-- Minimum cost at one supplied root, with a zero convention outside units. -/
noncomputable def minCost (n x : ℕ) : ℕ :=
  if hx : x % 3 ≠ 0 then
    Nat.find (show ∃ s : ℕ, Within n s x from ⟨4*n, covers_cheap n _ le_rfl x hx⟩)
  else 0

theorem minCost_le_of_within {n s x : ℕ} (h : Within n s x) : minCost n x ≤ s := by
  unfold minCost
  split
  · exact Nat.find_min' _ h
  · exact Nat.zero_le _

theorem within_minCost (n x : ℕ) (hx : x % 3 ≠ 0) : Within n (minCost n x) x := by
  rw [minCost, dite_eq_left hx]
  exact Nat.find_spec (show ∃ s : ℕ, Within n s x from ⟨4*n, covers_cheap n _ le_rfl x hx⟩)

theorem minCost_le_four (n x : ℕ) : minCost n x ≤ 4 * n := by
  by_cases hx : x % 3 ≠ 0
  · exact minCost_le_of_within (covers_cheap n _ le_rfl x hx)
  · simp [minCost, hx]

/-- Smallest budget that works for every positive integer unit. -/
noncomputable def worst (n : ℕ) : ℕ := Nat.find (covers_some n)

theorem covers_worst (n : ℕ) : Covers n (worst n) := Nat.find_spec _

theorem worst_le {n s : ℕ} (h : Covers n s) : worst n ≤ s := Nat.find_min' _ h

theorem worst_le_four (n : ℕ) : worst n ≤ 4 * n := worst_le (covers_cheap n _ le_rfl)

private def liftRoot (n e y : ℕ) : ℕ :=
  (((3 ^ (n+2) + 1) / 2) ^ e * (3 * y + 1)) % 3 ^ (n+2)

private theorem liftRoot_eq {n x y e : ℕ} (h : 2 ^ e * x = 3 * y + 1) :
    liftRoot n e (y % 3 ^ (n+1)) = x % 3 ^ (n+2) := by
  let d := (3 ^ (n+2) + 1) / 2
  have hp : 3 ^ (n+2) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have hi : d * 2 ≡ 1 [MOD 3 ^ (n+2)] := by
    rw [show d * 2 = 1 + 3 ^ (n+2) by dsimp [d]; omega]
    simp [Nat.ModEq]

  have hmod : 3 * (y % 3 ^ (n+1)) + 1 ≡ 3*y+1 [MOD 3^(n+2)] := by
    rw [pow_succ' 3 (n+1)]
    exact ((Nat.mod_modEq y (3^(n+1))).mul_left' 3).add_right 1
  change d ^ e * (3 * (y % 3 ^ (n+1)) + 1) ≡ x [MOD 3^(n+2)]
  refine (hmod.mul_left _).trans ?_
  rw [← h, ← mul_assoc, ← mul_pow]
  simpa using ((hi.pow e).mul_right x)

/-- A finite list of ternary cylinders supporting all legal words through the budget. -/
def roots : ℕ → ℕ → Finset ℕ
  | 0, _ => {1, 2}
  | n+1, s => (range s).biUnion fun k => (roots n (s-(k+1))).image (liftRoot n (k+1))

theorem Within.mem_roots {n s x : ℕ} (h : Within n s x) :
    x % 3^(n+1) ∈ roots n s := by
  induction n generalizing s x with
  | zero =>
    simp only [Within] at h
    simp only [roots, mem_insert, mem_singleton]
    omega
  | succ n ih =>
    obtain ⟨e, y, he, hs, hxy, hy⟩ := h
    cases e with
    | zero => omega
    | succ k =>
      rw [roots]
      exact mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), mem_image.mpr
        ⟨_, ih hy, liftRoot_eq hxy⟩⟩

private theorem choose_cumulative (n s : ℕ) :
    (∑ j ∈ range s, (s-(j+1)).choose n) = s.choose (n+1) := by
  simp_rw [Nat.add_comm _ 1, ← Nat.sub_sub]
  rw [sum_range_reflect (fun j => j.choose n)]
  rw [Nat.add_comm 1 n]
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem roots_card_le (n s : ℕ) : (roots n s).card ≤ 2 * s.choose n := by
  induction n generalizing s with
  | zero => simp [roots]
  | succ n ih =>
    rw [roots]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ k ∈ range s, 2 * (s-(k+1)).choose n :=
          sum_le_sum (fun k _ => card_image_le.trans (ih _))
      _ = 2 * s.choose (n+1) := by rw [← mul_sum, choose_cumulative]

theorem Covers.bound {n s : ℕ} (h : Covers n s) : 3 ^ n ≤ s.choose n := by
  let f : ℕ × ℕ → ℕ := fun p => 3 * p.1 + p.2 + 1
  have hc : ((range (3^n)) ×ˢ range 2).card ≤ (roots n s).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hp
      replace h₁ := mem_range.mp h₁
      replace h₂ := mem_range.mp h₂
      have hmod : f p % 3 ≠ 0 := by dsimp [f]; omega
      have hlt : f p < 3 ^ (n+1) := by rw [pow_succ]; dsimp [f]; omega
      change f p ∈ roots n s
      simpa only [Nat.mod_eq_of_lt hlt] using (h _ hmod).mem_roots
    · intro p hp r hr hpr
      have hp₂ := mem_range.mp (mem_product.mp hp).2
      have hr₂ := mem_range.mp (mem_product.mp hr).2
      dsimp [f] at hpr
      apply Prod.ext <;> omega
  rw [card_product, card_range, card_range] at hc
  have := hc.trans (roots_card_le n s)
  omega

theorem worst_lower {s n : ℕ} (hs : s.choose n < 3^n) : s < worst n := by
  by_contra! h
  exact hs.not_ge ((covers_worst n).bound.trans (Nat.choose_le_choose n h))

end Collatz.Carry
