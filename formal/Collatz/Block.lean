import Collatz.PairLifting

/-!
# Several paths driven by the same fresh bits

A point (q,x) represents the affine expression x + 3^q t, with
t the unrevealed part of the starting integer. Equal points agree
under every continuation, so it suffices to keep a finite set.
-/

namespace Collatz.Block

abbrev Point := ℕ × ℕ
abbrev Family := Finset Point

def next (u : Point) (b : Bool) : Point :=
  let x := u.2 + 3 ^ u.1 * b.toNat
  (u.1 + x % 2, shortcut x)

def advance (S : Family) (b : Bool) : Family := S.image fun u => next u b

def initial (D r : ℕ) : Family := (Finset.range D).image fun i => (0, r + i)

noncomputable def size (S : Family) : ℝ := S.card

noncomputable def center (z : ℝ) (b : Bool) : ℝ := (z + b.toNat) / 2

noncomputable def dev (z : ℝ) (u : Point) : ℝ :=
  Real.sqrt |(u.2 : ℝ) - (3 : ℝ) ^ u.1 * z|

noncomputable def mass (z : ℝ) (S : Family) : ℝ := ∑ u ∈ S, dev z u

noncomputable def fused (S : Family) : ℝ := if S.card ≤ 1 then 1 else 0

theorem mem_advance {u : Point} {S : Family} {b : Bool} :
    u ∈ advance S b ↔ ∃ v ∈ S, next v b = u := Finset.mem_image

theorem card_advance_le (S : Family) (b : Bool) : (advance S b).card ≤ S.card :=
  Finset.card_image_le

theorem size_advance_le (S : Family) (b : Bool) : size (advance S b) ≤ size S :=
  Nat.cast_le.mpr (card_advance_le S b)

/-- The difference of the extreme counts, zero on the empty family. -/
noncomputable def spread (S : Family) : ℝ :=
  if h : S.Nonempty then ((S.sup' h Prod.fst : ℕ) : ℝ) - ((S.inf' h Prod.fst : ℕ) : ℝ) else 0

end Collatz.Block
