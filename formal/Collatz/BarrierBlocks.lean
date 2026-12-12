import Collatz.BarrierResidue

/-!
# Adding source contributions with the counts fixed
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- Binary input class of a local block. -/
def piece (b u n : ℕ) : ℕ := shortcut^[b] n % 2^u

theorem piece_lt (b u n : ℕ) : piece b u n < 2^u :=
  Nat.mod_lt _ (Nat.two_pow_pos u)

theorem piece_count (b u n : ℕ) :
    oddInputs b n + oddInputs u (piece b u n) = oddInputs (b+u) n := by
  rw [oddInputs_add_steps, piece, odd_mod]

theorem offset_append (b u n : ℕ) :
    offset (b+u) n = 3^oddInputs u (piece b u n) * offset b n +
                     2^b * offset u (piece b u n) := by
  rw [piece, odd_mod, offset_mod]
  have h := offset_eq (b+u) n
  rw [oddInputs_add_steps, pow_add, pow_add, Nat.add_comm b u,
      iterate_add_apply, Nat.add_comm u b] at h
  linear_combination h - 3^oddInputs u (shortcut^[b] n) * (offset_eq b n)
    - 2^b * (offset_eq u (shortcut^[b] n))

/-- Contribution to the start, in the full modulus of the word. -/
noncomputable def contribution (k P b u n : ℕ) : ℕ :=
  2^b * src (k+P-b) (oddInputs (b+u) n) (offset u (piece b u n))

/-- A partial sum represents the prefix through b after clearing its power of three. -/
def Tracks (k P b n S : ℕ) : Prop :=
  2^(k+P) ∣ 3^oddInputs b n * S + offset b n

theorem tracks_zero (k P n : ℕ) : Tracks k P 0 n 0 := by
  simp [Tracks, offset, oddInputs]

theorem Tracks.step {k P b n S : ℕ} (h : Tracks k P b n S)
    (u : ℕ) (hb : b ≤ k) : Tracks k P (b+u) n (S+contribution k P b u n) := by
  unfold Tracks at *
  let q := oddInputs u (piece b u n)
  let z := src (k+P-b) (oddInputs (b+u) n) (offset u (piece b u n))
  have h₁ := dvd_mul_of_dvd_right h (3^q)
  have h₂ : 2^(k+P) ∣ 2^b * (3^oddInputs (b+u) n * z + offset u (piece b u n)) := by
    have hs := Nat.mul_dvd_mul_left (2^b) (src_dvd (k+P-b) (oddInputs (b+u) n)
      (offset u (piece b u n)))
    rw [← pow_add, Nat.add_sub_of_le (by omega : b ≤ k+P)] at hs
    exact hs
  convert dvd_add h₁ h₂ using 1
  unfold contribution z q
  rw [offset_append, ← piece_count, pow_add]
  ring

theorem Tracks.finish {k P n S : ℕ} (h : Tracks k P (k+P) n S) :
    S ≡ n [MOD 2^(k+P)] := by
  have hn : 2^(k+P) ∣ 3^oddInputs (k+P) n * n + offset (k+P) n := by
    rw [offset_eq]
    exact dvd_mul_right _ _
  exact Nat.ModEq.cancel_left_of_coprime (coprime _ _)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _)
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hn).symm))

end Collatz.Barrier
