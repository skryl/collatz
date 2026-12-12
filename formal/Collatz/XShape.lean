import Collatz.StrongLayout
import Collatz.XExcursion
import Collatz.BarrierSplitPair

/-!
# Recording the cut and suffix count for the middle energy
-/

namespace Collatz.Barrier.Strong.X

open Finset Function
open scoped Classical

open Shape

/-- In addition to the old shape and head, specify the location of the
middle cut and the number of odd inputs to its right. -/
def records (k m lo : ℕ) : Finset (Shape × ℕ × ℕ × ℕ) :=
  shapes k ×ˢ heads k (1000*m) lo ×ˢ range (1000*m+1) ×ˢ range (1000*m+1)

theorem records_card {k m lo : ℕ} (hk : 14000*m ≤ k) :
    (records k m lo).card ≤ 60 * (k+1)^8 := by
  unfold records
  simp only [card_product, card_range]
  have h : 1000*m+1 ≤ k+1 := by omega
  apply (Nat.mul_le_mul (shapes_card k)
    (Nat.mul_le_mul (heads_card _ _ _) (Nat.mul_le_mul h h))).trans
  exact le_of_eq (by ring)

/-- Upper bounds coming from the initial prefix slopes and the middle cut. -/
def initialBound (m f G : ℕ) : ℕ := 1000*m * 3^f * 2^(11*m/5+G)

def middleBound (m u v : ℕ) : ℕ := 1000*m * 2^u * 3^v

/-- The joint estimate caps the total number of trits charged in the
first and middle energy comparisons for this record. -/
structure Admissible (a : Shape) (H u v k m G n : ℕ) : Prop where
  tall : Tall k m G n
  fits : a.Fits k (1000*m) (1000*m) n H
  cut : NoSmall (1000*m) (k+1000*m-a.b) a.s
  le : u ≤ 1000*m
  suffix : oddInputs (1000*m-u) (piece u (1000*m-u) (a.y (1000*m) n)) = v
  middle : offset (1000*m) (a.y (1000*m) n) ≤ middleBound m u v
  height : 2^(1000*m) ≤ 2^u * 3^v
  joint : 3^(a.f+v) ≤ 2^(2116*m)

theorem record_exists {k m G lo n : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hg : G ≤ 70*m) (hn : lo ≤ n ∧ n < lo+2^k) (ht : Tall k m G n)
    (hr : Regular k m n) :
    ∃ w ∈ records k m lo, Admissible w.1 w.2.1 w.2.2.1 w.2.2.2 k m G n := by
  obtain ⟨b,hl,hb,hs⟩ := separated hm hk hg ht hr
  obtain ⟨a,ha,he,hf⟩ := shape_of_sum k (1000*m) b (1000*m) n _ hl hb (by omega)
    (rounded_at _ _ _ _ n hl hb)
  subst b
  obtain ⟨u,hu,v,hv,hc,ho,hp⟩ := split_height (1000*m) (a.y (1000*m) n)
  refine ⟨(a, n / 2^k % 2^(1000*m), u, v), mem_product.mpr ⟨ha, mem_product.mpr
    ⟨mem_heads hn.1 hn.2, mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),
      mem_range.mpr (Nat.lt_succ_of_le hv)⟩⟩⟩, ?_⟩
  refine ⟨ht,hf,?_,hu,hc,ho,hp,?_⟩
  · simpa only [hf.s] using hs
  · have he := piece_count u (1000*m-u) (a.y (1000*m) n)
    rw [hc, Nat.add_sub_of_le hu, y, piece, odd_mod] at he
    have h₁ := hr 0 (1000*m) a.b (1000*m) (by omega) hb le_rfl le_rfl
    rw [iterate_zero_apply, hf.f, show 1000*m+1000*m+116*m = 2116*m by omega] at h₁
    exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
      (show v ≤ oddInputs (1000*m) (shortcut^[a.b] n) by omega) a.f)).trans h₁

variable {a : Shape} {H u v k m G n : ℕ}

/-- Membership of all five local words in their summation domains. -/
theorem Admissible.local_mem (ha : Admissible a H u v k m G n) :
    a.v (1000*m) n < 2^(a.b-1000*m) ∧
    a.w k (1000*m) n < 2^(k-(a.b+1000*m)) ∧
    x (1000*m) n ∈ slab (1000*m) a.f (initialBound m a.f G) ∧
    a.y (1000*m) n ∈ splitSlab (1000*m) (a.s-a.g) (middleBound m u v) u v ∧
    z k (1000*m) n ∈ ending (1000*m) a.e := by
  have h := ha.fits
  refine ⟨piece_lt _ _ _, piece_lt _ _ _, mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),
    h.first_count, ?_⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),
      h.middle_count, ha.middle⟩, ha.suffix⟩,
    mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _), h.last_count⟩⟩
  rw [x, piece, offset_mod, iterate_zero_apply, ← h.f]
  exact ha.tall.numerator _ (by omega)

end Collatz.Barrier.Strong.X
