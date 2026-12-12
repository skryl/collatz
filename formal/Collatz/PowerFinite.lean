import Collatz.PowerTransfer
import Collatz.ClockGaps

/-!
# An integer coverage criterion on a sparse list of power probes
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

def miss (k : ℕ) (s : List ℕ) (b : ℕ) : Prop := ∀ j ∈ s, ¬By k 1 (unit j b)

def test (k : ℕ) (s : List ℕ) (b : ℕ) : Bool :=
  s.all fun j => !hit 1 k (unit j b)

theorem test_iff (k : ℕ) (s : List ℕ) (b : ℕ) :
    test k s b = true ↔ miss k s b := by
  simp [test,miss,List.all_eq_true,Bool.eq_false_iff]

def tally (k : ℕ) (s : List ℕ) (M : ℕ) : ℕ :=
  (List.range M).countP fun i => test k s (i+1)

theorem tally_eq (k : ℕ) (s : List ℕ) (M : ℕ) :
    tally k s M = count (miss k s) M := by
  rw [tally,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, test_iff] at hi
    exact mem_anchors.mpr ⟨by omega,by omega,hi.2⟩
  · intro i _ j _ h
    omega
  · intro n hn
    obtain ⟨hl,hu,hm⟩ := mem_anchors.mp hn
    refine ⟨n-1,?_,by omega⟩
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,test_iff]
    exact ⟨by omega,by rwa [Nat.sub_add_cancel hl]⟩

theorem none_le (k : ℕ) (s : List ℕ) (M : ℕ) :
    count (NoneHit s) M ≤ tally k s M := by
  rw [tally_eq]
  apply count_mono
  rintro b _ _ h j hj ⟨i,_,he⟩
  exact h j hj ⟨i,he⟩

theorem tally_le {s : List ℕ} {j : ℕ} (hj : j ∈ s) (k M : ℕ) :
    tally k s M ≤ count (Miss k 1) (16*M) := by
  rw [tally_eq]
  apply Finset.card_le_card_of_injOn (unit j)
  · intro b hb
    obtain ⟨h₁,h₂,hm⟩ := mem_anchors.mp hb
    have := size j b
    refine mem_anchors.mpr ⟨by omega,by omega,?_⟩
    intro i hi
    rw [show i = 0 by omega,Nat.add_zero]
    exact hm _ hj
  · exact (strict j).injective.injOn

/-- A clock at the bit length of the (slightly enlarged) sample. -/
def steps (L : ℕ) := 723*(L+5)/100

theorem steps_eq (L : ℕ) : steps L = Clock.hundredths 723 (16*2^L) := by
  have he : 16*2^L = (2:ℕ)^(L+4) := by rw [pow_add]; ring
  rw [he,Clock.hundredths,Clock.bits,Clock.dyadic_rank]
  rfl

theorem eventual {s : ℕ → List ℕ} (hs : ∀ L, ∃ j, j ∈ s L) (h : Conjecture) (d : ℕ) :
    ∀ᶠ L : ℕ in atTop, d * tally (steps L) (s L) (2^L) < 2^L := by
  obtain ⟨N,hN⟩ := full_of_conjecture (D := fun _ => 1)
    (fun _ => le_rfl) Clock.captures723 h (16*d)
  filter_upwards [eventually_ge_atTop N] with L hL
  obtain ⟨j,hj⟩ := hs L
  have hx : N ≤ 16*2^L :=
    (hL.trans Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [steps_eq]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 16)
  rw [← mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (tally_le hj _ _)) (hN _ hx)

/-- Any nonempty predetermined lists within a fixed multiple of the
square root of the sample rank give equivalent finite tests. -/
theorem list_iff {A : ℕ} {s : ℕ → List ℕ} (hs : ∀ L, ∀ j ∈ s L, j ≤ A*Nat.sqrt L)
    (hne : ∀ L, ∃ j, j ∈ s L) :
    (∀ d N : ℕ, ∃ L ≥ N, d * tally (steps L) (s L) (2^L) < 2^L) ↔ Conjecture := by
  constructor
  · intro h
    apply conjecture hs
    intro d N
    obtain ⟨L,hL,hm⟩ := h d N
    exact ⟨L,hL,lt_of_le_of_lt (Nat.mul_le_mul_left _ (none_le _ _ _)) hm⟩
  · intro h d N
    exact ((eventually_ge_atTop N).and (eventual hne h d)).exists

def probes (A L : ℕ) := List.range (A*Nat.sqrt L+1)

def misses (A L : ℕ) := tally (steps L) (probes A L) (2^L)

theorem integer_iff (A : ℕ) :
    (∀ d N : ℕ, ∃ L ≥ N, d * misses A L < 2^L) ↔
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 :=
  list_iff (A := A) (s := probes A) (fun _ _ hj => Nat.le_of_lt_succ (List.mem_range.mp hj))
    (fun _ => ⟨0,List.mem_range.mpr (Nat.succ_pos _)⟩)

example : unit 0 1 = 7 := by decide +kernel
example : unit 2 10 = 47 := by decide +kernel
example : tally 1 [0] 8 = 8 := by decide +kernel
example : misses 1 2 = 0 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
example : misses 1 6 = 5 := by decide +kernel

end Collatz.PowerList
