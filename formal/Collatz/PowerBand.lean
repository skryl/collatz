import Collatz.PowerCost

/-!
# Simultaneous transfer to lists of nearby units
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- A unit in the exact interior attached to depth j at anchor b.
The positive margin H counts aligned subintervals. -/
def InBand (H j b y : ℕ) : Prop :=
  y%3 ≠ 0 ∧ 4*3^j*(b*H) + 2^rank j ≤ 2^rank j*y ∧
    2^rank j*y ≤ 4*3^j*(b*H+H)

theorem unit_band (b j : ℕ) : InBand 1 j b (unit j b) := by
  simpa only [InBand,mul_one] using And.intro (bounds j b).2.2 (scaled j b)

theorem InBand.pos {H j b y : ℕ} (h : InBand H j b y) : 0 < y := by
  have := h.1
  omega

theorem InBand.window {H j b y : ℕ} (h : InBand H j b y) :
    raw j (b*H) < y ∧ y ≤ raw j (b*H) + 8*H := by
  have hp : 0 < 2^rank j := by positivity
  obtain ⟨ha,hb⟩ := raw_bounds j (b*H)
  have h₁ := h.2.1
  have h₂ := h.2.2
  have h₃ : 4*3^j*H ≤ 2^rank j*(8*H) := by
    calc
      _ ≤ 4*(2^rank j*2)*H := by gcongr; exact (rank_bounds j).2.le
      _ = _ := by ring
  rw [mul_add] at h₂
  rw [mul_add, mul_one] at hb
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    omega
  · apply Nat.le_of_lt_succ
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [Nat.succ_eq_add_one,mul_add,mul_one,mul_add]
    omega

theorem InBand.locate {H j b y w : ℕ} (h : InBand H j b y)
    (ht : bitsNeeded j ≤ w+rank j) :
    ∃ x : ℕ, b*(H*span w) < x ∧ x ≤ b*(H*span w) + H*span w ∧ x%3 ≠ 0 ∧
      shortcut^[w+rank j] x = y ∧ oddInputs (w+rank j) x = j := by
  apply ((bits_test j).later ht _ h.1).locate
  · calc
      _ ≤ 3^j*(b*(H*span w)) + 2^(w+rank j) :=
        Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) ht) _
      _ = 2^w*(4*3^j*(b*H) + 2^rank j) := by rw [pow_add,span]; ring
      _ ≤ 2^w*(2^rank j*y) := Nat.mul_le_mul_left _ h.2.1
      _ = _ := by rw [← mul_assoc,← pow_add]
  · rw [pow_add,mul_assoc]
    apply (Nat.mul_le_mul_left _ h.2.2).trans
    unfold span
    exact le_of_eq (by ring)

/-- The scanner includes every admissible unit of the stated band. -/
def band (H j b : ℕ) : List ℕ :=
  ((List.range (8*H)).map fun i => raw j (b*H)+1+i).filter fun y =>
    decide (y%3 ≠ 0 ∧ 4*3^j*(b*H) + 2^rank j ≤ 2^rank j*y ∧
      2^rank j*y ≤ 4*3^j*(b*H+H))

theorem mem_band {H j b y : ℕ} : y ∈ band H j b ↔ InBand H j b y := by
  simp only [band,List.mem_filter,decide_eq_true_eq,List.mem_map,List.mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨ha,hb⟩ := h.window
  exact ⟨y-(raw j (b*H)+1),by omega,by omega⟩

def bands (J H b : ℕ) : List ℕ := (List.range (J+1)).flatMap fun j => band H j b

theorem mem_bands {J H b y : ℕ} : y ∈ bands J H b ↔ ∃ j ≤ J, InBand H j b y := by
  simp only [bands,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff,mem_band]

theorem bands_length (J H b : ℕ) : (bands J H b).length ≤ (J+1)*(8*H) := by
  have aux (l : List ℕ) :
      (l.flatMap fun j => band H j b).length ≤ l.length*(8*H) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have h : (band H j b).length ≤ 8*H := by
        apply List.length_filter_le _ _ |>.trans
        simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add ih h
  simpa only [List.length_range,bands] using aux (List.range (J+1))

/-- Subselections can depend freely on the anchor and may be out of order. -/
def Admissible (J H : ℕ) (s : ℕ → List ℕ) : Prop :=
  ∀ b, 1 ≤ b → ∀ y ∈ s b, y ∈ bands J H b

theorem plain_admissible {s : List ℕ} {J : ℕ} (hs : ∀ j ∈ s, j ≤ J) :
    Admissible J 1 (fun b => s.map fun j => unit j b) := by
  intro b _ y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact mem_bands.mpr ⟨j,hs j hj,unit_band b j⟩

/-- Count anchors where the selected probes miss a finite ordinary deadline. -/
def failures (k : ℕ) (s : ℕ → List ℕ) (M : ℕ) : ℕ :=
  (List.range M).countP fun i => (s (i+1)).all fun y => !hit 1 k y

theorem failures_eq (k : ℕ) (s : ℕ → List ℕ) (M : ℕ) :
    failures k s M = count (fun b => ∀ y ∈ s b, ¬By k 1 y) M := by
  rw [failures, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range,List.all_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hit_iff] at hi
    exact mem_anchors.mpr ⟨by omega,by omega,hi.2⟩
  · intro i _ j _ h
    omega
  · intro n hn
    obtain ⟨hl,hu,hm⟩ := mem_anchors.mp hn
    refine ⟨n-1,?_,by omega⟩
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,List.all_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hit_iff]
    exact ⟨by omega,by rwa [Nat.sub_add_cancel hl]⟩

theorem failures_map (k : ℕ) (s : List ℕ) (M : ℕ) :
    failures k (fun b => s.map fun j => unit j b) M = tally k s M := by
  rw [failures_eq,tally_eq]
  unfold miss
  simp

theorem Admissible.transfer {s : ℕ → List ℕ} {H J w : ℕ}
    (hs : Admissible J H s) (hH : 0 < H) (hw : extra J ≤ w) (k M : ℕ) :
    count (Misses (2*(H*span w))) (M*(H*span w)) ≤ failures k s M * (H*span w) := by
  rw [failures_eq]
  have hd : 0 < H*span w := by unfold span; positivity
  apply transfer_aligned M hd
  intro b hb ymiss y hy
  obtain ⟨j,hj,ht⟩ := mem_bands.mp (hs b hb y hy)
  obtain ⟨x,hx,hx',_,he,_⟩ := ht.locate ((extra_le_iff J w).mp hw _ hj)
  have h₀ := ymiss (x-(b*(H*span w)+1)) (by omega)
  rw [Nat.add_sub_of_le hx] at h₀
  have hyf : Fails y := by rwa [← he,fails_shortcut_iterate]
  rintro ⟨i,_,hi⟩
  exact hyf ⟨i,hi⟩

end Collatz.PowerList
