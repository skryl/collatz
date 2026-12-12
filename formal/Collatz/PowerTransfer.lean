import Collatz.PowerUnit
import Collatz.DeadlineCheck

/-!
# Counting aligned blocks of explicit probes
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- No probe in the list ever reaches one. -/
def NoneHit (s : List ℕ) (b : ℕ) := ∀ j ∈ s, Fails (unit j b)

private theorem inside {n D : ℕ} (hn : 1 ≤ n) (hd : 0 < D)
    (hf : Misses (2*D) n) :
    Misses D (((n-1)/D + 1)*D + 1) := by
  have ha := Nat.lt_div_mul_add (a := n-1) hd
  have hb := Nat.div_mul_le_self (n-1) D
  rw [add_mul,one_mul]
  intro i hi
  have hx : n ≤ (n-1)/D*D + D + 1 + i := by omega
  have h := hf ((n-1)/D*D + D + 1 + i - n) (by omega)
  rwa [Nat.add_sub_of_le hx] at h

/-- An interval twice as long as an aligned block contains such a
block. At most one block length of anchors maps to each block. -/
theorem transfer_aligned {P : ℕ → Prop} {D : ℕ} (M : ℕ) (hd : 0 < D)
    (h : ∀ b, 1 ≤ b → Misses D (b*D+1) → P b) :
    count (Misses (2*D)) (M*D) ≤ count P M * D := by
  unfold count
  conv_rhs => rw [← card_range D,← card_product]
  apply card_le_card_of_injOn (fun n => ((n-1)/D+1,(n-1)%D))
  · intro n hn
    obtain ⟨ha,hb,hm⟩ := mem_anchors.mp hn
    have hu := (Nat.div_lt_iff_lt_mul hd).mpr (show n-1 < M*D from
      lt_of_lt_of_le (by omega) hb)
    refine mem_product.mpr ⟨mem_anchors.mpr ⟨Nat.succ_pos _,hu,?_⟩,
      mem_range.mpr (Nat.mod_lt _ hd)⟩
    exact h _ (Nat.succ_pos _) (inside ha hd hm)
  · intro n hn n' hn' he
    have h₁ := (mem_anchors.mp hn).1
    have h₂ := (mem_anchors.mp hn').1
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hh := Nat.div_add_mod (n-1) D
    rw [Nat.add_right_cancel he₁,he₂,Nat.div_add_mod] at hh
    omega

theorem transfer (s : List ℕ) (M w : ℕ)
    (h : ∀ j ∈ s, bitsNeeded j ≤ w+rank j) :
    count (Misses (2*span w)) (M*span w) ≤ count (NoneHit s) M * span w := by
  apply transfer_aligned M (by unfold span; positivity)
  exact fun _ _ hf j hj => aligned hf j (h j hj)

/-- The time allowance is a multiple of the number of tested
indices only through their maximum. The indices can have gaps. -/
theorem fixed_span (s : List ℕ) (M J : ℕ) (h : ∀ j ∈ s, j ≤ J) :
    count (Misses (2*span (4*J))) (M*span (4*J)) ≤ count (NoneHit s) M * span (4*J) :=
  transfer s M (4*J) fun j hj => (all_bits j).trans (by have := h j hj; omega)

private theorem width_power (A X : ℕ) : width X ^ A ≤ criticalWidth A X := by
  apply Nat.le_floor
  have ht := (width_le X).trans_eq (show criticalWidth 1 X =
    ⌊Real.exp (1 * Real.sqrt (Real.log X))⌋₊ from rfl)
  have hh : (width X:ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := by
    rw [one_mul] at ht
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  rw [Real.exp_nat_mul,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _

def block (A L : ℕ) := span (4*(A*Nat.sqrt L))

theorem block_pos (A L : ℕ) : 0 < block A L := by unfold block span; positivity

theorem block_le {L : ℕ} (hL : 0 < L) (A : ℕ) :
    2*block A L ≤ criticalWidth ((4*A+3:ℕ) : ℝ) (2^L * block A L) := by
  let X := 2^L * block A L
  have hx : L ≤ X.log2 :=
    (Nat.le_log2 (show X ≠ 0 from (Nat.mul_pos (Nat.two_pow_pos L) (block_pos A L)).ne')).mpr
      (Nat.le_mul_of_pos_right _ (block_pos _ _))
  have hs := Nat.sqrt_le_sqrt hx
  have hh : 1 ≤ L.sqrt := Nat.le_sqrt.mpr hL
  apply le_trans _ (width_power (4*A+3) X)
  have he : 2*block A L = 2^(4*(A*L.sqrt)+3) := by
    rw [block,span,pow_add]
    ring
  rw [he,width,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left (4*A) hs]

theorem critical_transfer {A L : ℕ} (hL : 0 < L) (s : List ℕ)
    (h : ∀ j ∈ s, j ≤ A*L.sqrt) :
    count (Misses (criticalWidth ((4*A+3:ℕ) : ℝ) (2^L*block A L))) (2^L*block A L) ≤
      count (NoneHit s) (2^L)*block A L := by
  apply le_trans _ (fixed_span s (2^L) _ h)
  exact count_mono (fun _ _ _ hm => misses_mono (block_le hL A) hm)

/-- The missed fraction on one fixed multiple of the square-root scale
suffices. Lists at different ranks need not be nested. -/
theorem conjecture {A : ℕ} {s : ℕ → List ℕ}
    (hs : ∀ L, ∀ j ∈ s L, j ≤ A*Nat.sqrt L)
    (small : ∀ d N : ℕ, ∃ L ≥ N, d * count (NoneHit (s L)) (2^L) < 2^L) :
    Conjecture := by
  apply conjecture_of_critical_windows (show (0:ℝ) < ((4*A+3:ℕ):ℝ) by positivity)
  intro d N
  obtain ⟨L,hL,h⟩ := small d (N+1)
  refine ⟨2^L*block A L,?_,?_⟩
  · exact (show N ≤ 2^L from (show N ≤ L by omega).trans Nat.lt_two_pow_self.le).trans
      (Nat.le_mul_of_pos_right _ (block_pos A L))
  · have hh := critical_transfer (by omega : 0 < L) (s L) (hs L)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hh) (by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right h (block_pos A L))

end Collatz.PowerList
