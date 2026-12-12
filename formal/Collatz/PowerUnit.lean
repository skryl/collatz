import Collatz.ForcedInterior
import Collatz.ForcedRemainder

/-!
# Unit probes along normalized powers of three
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- A simple explicit cutoff suffices at all depths, including zero. -/
theorem all_bits (j : ℕ) : bitsNeeded j ≤ 4*j := by
  apply bits_of_allowance
  induction j with
  | zero => simp [Forced.allowance]
  | succ j ih =>
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (worst_le_four j)
    rw [Forced.allowance,Nat.mul_succ,pow_add]
    omega

def rank (j : ℕ) := (3^j : ℕ).log2

def raw (j b : ℕ) := (4 * 3^j * b) / 2^rank j

def unit (j b : ℕ) :=
  let q := raw j b
  if q%3 = 1 then q+3 else q+2

theorem bounds (j b : ℕ) : raw j b + 2 ≤ unit j b ∧ unit j b ≤ raw j b + 3 ∧
    unit j b % 3 ≠ 0 := by
  unfold unit
  dsimp
  split <;> omega

theorem rank_bounds (j : ℕ) : 2^rank j ≤ 3^j ∧ 3^j < 2^rank j * 2 := by
  have hp : (3:ℕ)^j ≠ 0 := by positivity
  rw [← pow_succ]
  exact ⟨Nat.log2_self_le hp,(Nat.log2_lt hp).mp (Nat.lt_succ_self _)⟩

theorem raw_bounds (j b : ℕ) : 2^rank j*raw j b ≤ 4*3^j*b ∧
    4*3^j*b < 2^rank j * (raw j b+1) := by
  have h := Nat.mod_lt (4*3^j*b) (show 0 < 2^rank j by positivity)
  have hh := Nat.mod_add_div (4*3^j*b) (2^rank j)
  rw [mul_add,mul_one]
  unfold raw
  omega

theorem size (j b : ℕ) : 4*b+2 ≤ unit j b ∧ unit j b ≤ 8*b+3 := by
  obtain ⟨h₁,h₂,_⟩ := bounds j b
  obtain ⟨h₃,h₄⟩ := rank_bounds j
  obtain ⟨h₅,h₆⟩ := raw_bounds j b
  have hp : 0 < 2^rank j := by positivity
  constructor
  · apply le_trans _ h₁
    have ht : 4*b < raw j b + 1 := by
      apply lt_of_mul_lt_mul_left _ hp.le
      apply lt_of_le_of_lt _ h₆
      rw [← mul_assoc, Nat.mul_comm (2^rank j) 4]
      gcongr
    omega
  · apply le_trans h₂
    have ht : raw j b ≤ 8*b := by
      apply le_of_mul_le_mul_left _ hp
      apply h₅.trans
      calc
        _ ≤ 4*(2^rank j*2)*b := by gcongr
        _ = 2^rank j*(8*b) := by ring
    omega

theorem strict (j : ℕ) : StrictMono (unit j) := by
  intro a b hab
  obtain ⟨h₁,_,_⟩ := bounds j b
  obtain ⟨_,h₂,_⟩ := bounds j a
  have he : raw j a + 4 ≤ raw j b := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^rank j)).mpr
    have hc := (raw_bounds j a).1
    rw [add_mul,mul_comm (raw j a)]
    calc
      _ ≤ 4*3^j*a+4*3^j := Nat.add_le_add hc (Nat.mul_le_mul_left _ (rank_bounds j).1)
      _ = 4*3^j*(a+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hab
  omega

/-- Bounds with one full unit of room at the left endpoint. -/
theorem scaled (j b : ℕ) : 4*3^j*b + 2^rank j ≤ 2^rank j*unit j b ∧
    2^rank j*unit j b ≤ 4*3^j*(b+1) := by
  obtain ⟨hl,hr,_⟩ := bounds j b
  obtain ⟨ha,hb⟩ := raw_bounds j b
  have hm := (rank_bounds j).1
  have h₁ := Nat.mul_le_mul_left (2^rank j) hl
  have h₂ := Nat.mul_le_mul_left (2^rank j) hr
  rw [mul_add,mul_one] at hb
  rw [mul_add] at h₁ h₂
  rw [mul_add (4*3^j),mul_one]
  omega

def span (w : ℕ) := 4*2^w

/-- Every tested value has an inverse in the same aligned interval,
with the prescribed number of odd inputs. -/
theorem preimage (j b w : ℕ) (h : bitsNeeded j ≤ w + rank j) :
    ∃ x : ℕ, b*span w < x ∧ x ≤ b*span w + span w ∧ x%3 ≠ 0 ∧
      shortcut^[w+rank j] x = unit j b ∧ oddInputs (w+rank j) x = j := by
  apply ((bits_test j).later h _ (bounds j b).2.2).locate
  · calc
      _ ≤ 3^j*(b*span w) + 2^(w+rank j) :=
        Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) h) _
      _ = 2^w*(4*3^j*b+2^rank j) := by rw [pow_add,span]; ring
      _ ≤ 2^w*(2^rank j*unit j b) := Nat.mul_le_mul_left _ (scaled j b).1
      _ = _ := by rw [← mul_assoc,← pow_add]
  · rw [pow_add,mul_assoc]
    apply (Nat.mul_le_mul_left _ (scaled j b).2).trans
    unfold span
    exact le_of_eq (by ring)

theorem aligned {b w : ℕ} (hf : Misses (span w) (b*span w+1))
    (j : ℕ) (h : bitsNeeded j ≤ w + rank j) : Fails (unit j b) := by
  obtain ⟨x,hx,hx',_,he,_⟩ := preimage j b w h
  rw [← he,fails_shortcut_iterate]
  have h₀ := hf (x-(b*span w+1)) (by omega)
  rwa [Nat.add_sub_of_le hx] at h₀

end Collatz.PowerList
