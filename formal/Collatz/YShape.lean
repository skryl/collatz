import Collatz.YShapeBase
import Collatz.YHeight
import Collatz.BarrierSplitPair

/-!
# Recording the lengths, moving date and suffix cut
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function Shape
open scoped Classical

/-- The four extra coordinates are the first and second active lengths,
the binary prefix length in the second block, and the odd suffix count. -/
def records (k m lo : ℕ) : Finset (Shape × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let I := range (1000*m+1)
  shapes k ×ˢ heads k (1000*m) lo ×ˢ I ×ˢ I ×ˢ I ×ˢ I

theorem records_card_of_length {k m lo : ℕ} (hk : 1000*m ≤ k) :
    (records k m lo).card ≤ 60 * (k+1)^10 := by
  unfold records
  simp only [card_product, card_range]
  have h : 1000*m+1 ≤ k+1 := by omega
  apply (Nat.mul_le_mul (shapes_card k)
    (Nat.mul_le_mul (heads_card _ _ _) (Nat.mul_le_mul h
      (Nat.mul_le_mul h (Nat.mul_le_mul h h))))).trans
  exact le_of_eq (by ring)

theorem records_card {k m lo : ℕ} (hk : 12100*m ≤ k) :
    (records k m lo).card ≤ 60 * (k+1)^10 := by
  exact records_card_of_length (by omega)

def initialBound (m f G : ℕ) (W : ℕ := 11*m/5) : ℕ := 1000*m * 3^f * 2^(W+G)

def middleBound (m u v : ℕ) : ℕ := 1000*m * 2^u * 3^v

/-- The two trit costs are limited separately. Counting fewer trits in
the suffix may require charging more binary prefix digits. -/
structure AdmissibleAt (W : ℕ) (a : Shape) (H L J u v k m G n : ℕ) : Prop where
  tall : TallAt k m W G n
  fits : Fits a k (1000*m) L J n H
  cut : NoSmall (1000*m) (k+1000*m-a.b) a.s
  short : L ≤ 1000*m
  span : 2^(1000*m) ≤ 3^a.f * 2^(W+G)
  le : u ≤ J
  suffix : oddInputs (J-u) (piece u (J-u) (a.y J n)) = v
  middle : offset J (a.y J n) ≤ middleBound m u v
  height : 2^(1000*m) ≤ 2^u * 3^v
  first : a.f ≤ 631*m
  last : v ≤ 631*m
  gap : u+v ≤ 1000*m

abbrev Admissible (a : Shape) (H L J u v k m G n : ℕ) :=
  AdmissibleAt (11*m/5) a H L J u v k m G n

theorem record_exists_at {k m W G lo n : ℕ} (hw : W ≤ 11*m/5) (hs : Slide k m G) (hk : 2000*m ≤ k)
    (hg : G ≤ 70*m) (hn : lo ≤ n ∧ n < lo+2^k) (ht : TallAt k m W G n) :
    ∃ w ∈ records k m lo, AdmissibleAt W w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
      w.2.2.2.2.2 k m G n := by
  obtain ⟨L,b,J,hL,hl,hJ,hb,hf,h₁,h₂,h₃,hs⟩ := separated_at hw hs hk hg ht
  obtain ⟨a,ha,he,h⟩ := shape_of_sum k (1000*m) b L J n _ hl hb (by omega)
    (rounded_at _ _ _ _ _ n hl hb)
  subst b
  obtain ⟨u,v,huv,hv,hc,ho,hp,hq⟩ := split_both J (a.y J n)
  rw [h.middle_count] at hv hq
  rw [h.f] at hf h₁
  rw [h.s, h.g] at h₂ h₃
  rw [h.s] at hs
  refine ⟨(a, n / 2^k % 2^(1000*m), L,J,u,v), ?_,
    ⟨ht,h,hs,hL,h₁,(by omega : u ≤ J),hc,?_,?_,hf,(by omega : v ≤ 631*m),(by omega : u+v ≤ 1000*m)⟩⟩
  · simp only [records, mem_product, mem_range]
    exact ⟨ha,mem_heads hn.1 hn.2,by omega,by omega,by omega,by omega⟩
  · exact ho.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ))
  · rcases h₃ with hj|hj
    · rwa [hj] at hp
    · exact hj.trans hq

theorem record_exists_of_slide {k m G lo n : ℕ} (hs : Slide k m G) (hk : 2000*m ≤ k)
    (hg : G ≤ 70*m) (hn : lo ≤ n ∧ n < lo+2^k) (ht : Tall k m G n) :
    ∃ w ∈ records k m lo, Admissible w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
      w.2.2.2.2.2 k m G n :=
  record_exists_at le_rfl hs hk hg hn ht

theorem record_exists {k m G lo n : ℕ} (hm : 1000 ≤ m) (hk : 12100*m ≤ k)
    (hg : G ≤ 70*m) (hn : lo ≤ n ∧ n < lo+2^k) (ht : Tall k m G n) :
    ∃ w ∈ records k m lo, Admissible w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
      w.2.2.2.2.2 k m G n := by
  exact record_exists_of_slide (slide hm hk hg) (by omega) hg hn ht

variable {a : Shape} {H L J u v k m G n : ℕ}

/-- Membership of all five local words in their summation domains. -/
theorem AdmissibleAt.local_mem {W : ℕ} (ha : AdmissibleAt W a H L J u v k m G n) :
    a.v L n < 2^(a.b-L) ∧
    a.w k J n < 2^(k-(a.b+J)) ∧
    x L n ∈ slab L a.f (initialBound m a.f G W) ∧
    a.y J n ∈ splitSlab J (a.s-a.g) (middleBound m u v) u v ∧
    z k (1000*m) n ∈ ending (1000*m) a.e := by
  have h := ha.fits
  refine ⟨piece_lt _ _ _, piece_lt _ _ _, mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),
    h.first_count, ?_⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),
      h.middle_count, ha.middle⟩, ha.suffix⟩,
    mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _), h.last_count⟩⟩
  rw [x, piece, offset_mod, iterate_zero_apply, ← h.f]
  exact (ha.tall.numerator _ (ha.short.trans (by omega))).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha.short))

theorem Admissible.local_mem (ha : Admissible a H L J u v k m G n) :
    a.v L n < 2^(a.b-L) ∧
    a.w k J n < 2^(k-(a.b+J)) ∧
    x L n ∈ slab L a.f (initialBound m a.f G) ∧
    a.y J n ∈ splitSlab J (a.s-a.g) (middleBound m u v) u v ∧
    z k (1000*m) n ∈ ending (1000*m) a.e :=
  AdmissibleAt.local_mem ha

end Collatz.Barrier.Strong.Y
