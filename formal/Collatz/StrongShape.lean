import Collatz.StrongLayout
import Collatz.StrongExcursion
import Collatz.StrongResidue

/-!
# Two numerator bounds for a translated shape
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

open Shape

/-- The last coordinate splits the excess between the two full blocks. -/
def records (k m lo : ℕ) : Finset (Shape × ℕ × ℕ) :=
  shapes k ×ˢ heads k (1000*m) lo ×ˢ range (78*m+1)

theorem records_card {k m lo : ℕ} (hk : 14000*m ≤ k) :
    (records k m lo).card ≤ 60 * (k+1)^7 := by
  unfold records
  rw [card_product, card_product, card_range]
  apply (Nat.mul_le_mul (shapes_card k)
    (Nat.mul_le_mul (heads_card _ _ _) (show 78*m+1 ≤ k+1 by omega))).trans
  exact le_of_eq (by ring)

/-- Retain the homogeneous tests, the local heights and the chosen separation. -/
structure Admissible (a : Shape) (H d k m n : ℕ) : Prop where
  tall : Tall k m n
  fits : a.Fits k (1000*m) (1000*m) n H
  cut : NoSmall (1000*m) (k+1000*m-a.b) a.s
  le : d ≤ 78*m
  first : Height n 0 (1000*m) d
  middle : Height n a.b (1000*m) (78*m+1-d)

theorem record_exists {k m lo n : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hn : lo ≤ n ∧ n < lo+2^k) (ht : Tall k m n) (hr : Regular k m n) :
    ∃ w ∈ records k m lo, Admissible w.1 w.2.1 w.2.2 k m n := by
  obtain ⟨b,hl,hb,hs⟩ := separated hm hk ht hr
  obtain ⟨d,hd,h₁,h₂⟩ := heights hr hl hb
  obtain ⟨a,ha,he,hf⟩ := shape_of_sum k (1000*m) b (1000*m) n _ hl hb (by omega)
    (rounded_at _ _ _ _ n hl hb)
  subst b
  refine ⟨(a, n / 2^k % 2^(1000*m), d), mem_product.mpr ⟨ha, mem_product.mpr
    ⟨mem_heads hn.1 hn.2,mem_range.mpr (Nat.lt_succ_of_le hd)⟩⟩, ?_⟩
  refine ⟨ht,hf,?_,hd,h₁,h₂⟩
  simpa only [hf.s] using hs

def initialBound (m f d : ℕ) : ℕ :=
  min (1000*m * 2^(1000*m+d)) (1000*m * 3^f * 2^(6*m/5))

def middleBound (m d : ℕ) : ℕ :=
  1000*m * 2^(1000*m+(78*m+1-d))

variable {a : Shape} {H d k m n : ℕ}

/-- The first bound uses every prefix and suffix. The other uses just the suffixes. -/
theorem Admissible.local_mem (ha : Admissible a H d k m n) :
    a.v (1000*m) n < 2^(a.b-1000*m) ∧
    a.w k (1000*m) n < 2^(k-(a.b+1000*m)) ∧
    x (1000*m) n ∈ slab (1000*m) a.f (initialBound m a.f d) ∧
    a.y (1000*m) n ∈ slab (1000*m) (a.s-a.g) (middleBound m d) ∧
    z k (1000*m) n ∈ ending (1000*m) a.e := by
  have h := ha.fits
  refine ⟨piece_lt _ _ _, piece_lt _ _ _, mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),
    h.first_count, ?_⟩, mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _), h.middle_count, ?_⟩,
    mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _), h.last_count⟩⟩
  · rw [x, piece, offset_mod]
    refine le_min ha.first.numerator ?_
    rw [iterate_zero_apply, ← h.f]
    exact ha.tall.numerator _ (by omega)
  · rw [y, piece, offset_mod]
    exact ha.middle.numerator

end Collatz.Barrier.Strong
