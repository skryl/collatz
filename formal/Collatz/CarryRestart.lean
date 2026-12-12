import Collatz.CarrySegment

/-!
# Return blocks form a finite carry experiment

Each date exposes only the hidden coordinate at a block boundary.
The conditional choices over r blocks are exactly r fresh fair bits.
The summary has linearly many values and decodes each string with the
affine numerator, so its weighted total is exponentially small.
-/

namespace Collatz.Carry

open Finset
noncomputable section
namespace Return

def stage (n z j : ℕ) : Stage where
  Ω := Bits j
  O := Unit
  law := coin j
  obs _ := ()
  z t := play (child n) j z t

def packet (n r z : ℕ) : Packet Unit where
  A := Bits r
  S := Fin ((4*n+12)*r+1)
  law := coin r
  summary t := ⟨(segment n r z t).sum, Nat.lt_succ_of_le (segment_cost n r z t)⟩
  output _ := ()
  power s := s.val
  shift _ := 0
  noise t := offset n r z t

theorem packet_num (n r z : ℕ) (t : Bits r) :
    (packet n r (z % radix n ^ r)).num z t =
      (radix n : ℤ) ^ r * play (child n) r z t := by
  change 2 ^ (segment n r (z % radix n ^ r) t).sum * (z:ℤ) +
    offset n r (z % radix n ^ r) t + 0 = _
  rw [segment_mod, offset_mod, offset]
  ring

private theorem packet_low (n r z : ℕ) (t : Bits r) :
    (packet n r ((z : ℤ) : ZMod (radix n ^ r)).val).num z t =
      (radix n : ℤ) ^ r * play (child n) r z t := by
  rw [Int.cast_natCast, ZMod.val_natCast]
  exact packet_num n r z t

def link (n z j r : ℕ) : Link (radix n) r (stage n z j) (stage n z (j+r)) where
  draw _ w := packet n r w.val
  divisible t _ u _ := by
    exact ⟨_, packet_low n r (play (child n) j z t) u⟩
  step f := by
    change (coin (j+r)).expct (fun t => f () (play (child n) (j+r) z t)) =
      (coin j).expct (fun t =>
        (coin r).expct fun u =>
          f () ((packet n r (((play (child n) j z t : ℤ) :
            ZMod (radix n ^ r)).val)).num (play (child n) j z t) u / (radix n : ℤ)^r))
    have hq : 0 < (radix n : ℤ) ^ r := by unfold radix; positivity
    simp only [packet_low, Int.mul_ediv_cancel_left _ hq.ne']
    exact coin_play (child n) j r z (fun y => f () y)

private theorem weight_bound {k r : ℕ} (hr : 25*k ≤ r) :
    ((k*r+1 : ℕ) : ℝ) * (1/2)^r ≤ (3/4)^r := by
  have h : 1 + (r:ℝ)/5 ≤ (6/5:ℝ)^r := by
    clear hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      push_cast
      linarith only [ih, Nat.cast_nonneg (α := ℝ) r]
  have hk : (25:ℝ) * k ≤ r := by exact_mod_cast hr
  have hh : ((k*r+1 : ℕ) : ℝ) ≤ (1 + (r:ℝ)/5)^2 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r), Nat.cast_nonneg (α := ℝ) r]
  apply le_trans (mul_le_mul_of_nonneg_right (hh.trans
    (pow_le_pow_left₀ (by positivity) h 2)) (by positivity))
  rw [← pow_mul, mul_comm r, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) r

theorem packet_good {n r : ℕ} (z : ℕ) (hr : 25*(4*n+12) ≤ r) :
    (packet n r z).Good (radix n) (4*n+14) r (3/4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t u _ _ hs ho
    exact decode (n := n) (z := z) (r := r) (congrArg Fin.val hs) ho
  · intro t _
    exact offset_bound n r z t (by omega)
  · refine ⟨fun _ => (1/2)^r, fun _ => by positivity, fun _ => le_rfl, ?_⟩
    change (∑ _ : Fin ((4*n+12)*r+1), (1/2:ℝ)^r) ≤ _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact weight_bound hr

theorem runs (n : ℕ) :
    Runs (stage n) (radix n) (4*n+14) (25*(4*n+12)) (3/4) := by
  intro z j r _
  refine ⟨link n z j r, ?_⟩
  intro hr t _
  exact packet_good ((stage n z j).low (radix n) r t).val hr

end Return
end

end Collatz.Carry
