import Mathlib.Tactic.LinearCombination
import Collatz.CarryAffine

/-! # Consecutive low-digit partitions of a signed integer -/

namespace Collatz.Carry
noncomputable section

def lo (q g : ℕ) (z : ℤ) : ZMod (q^g) := ↑z

def part (q g k : ℕ) (z : ℤ) : ZMod (q^k) := ↑(z / (q:ℤ)^g)

def symbol (q g : ℕ) (z : ℤ) : ZMod q := ↑(z / (q:ℤ)^g)

variable {q g k : ℕ} {x y : ℤ}

theorem lo_iff : lo q g x = lo q g y ↔ x % (q:ℤ)^g = y % (q:ℤ)^g := by
  rw [lo, lo, ZMod.intCast_eq_intCast_iff, Int.natCast_pow]
  rfl

theorem lo_dvd : lo q g x = lo q g y ↔ (q:ℤ)^g ∣ y-x := by
  rw [lo, lo, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow]

theorem lo_mono (h : lo q k x = lo q k y) (hk : g ≤ k) : lo q g x = lo q g y :=
  lo_dvd.mpr ((pow_dvd_pow (q:ℤ) hk).trans (lo_dvd.mp h))

private theorem decomp (h : lo q g x = lo q g y) :
    y-x = (q:ℤ)^g * (y / (q:ℤ)^g - x / (q:ℤ)^g) := by
  rw [mul_sub]
  linarith only [Int.emod_add_mul_ediv x ((q:ℤ)^g),
    Int.emod_add_mul_ediv y ((q:ℤ)^g), lo_iff.mp h]

variable [NeZero q]

theorem lo_pair :
    lo q (g+k) x = lo q (g+k) y ↔
      lo q g x = lo q g y ∧ part q g k x = part q g k y := by
  have hq : 0 < q := NeZero.pos _
  have hr (h : lo q g x = lo q g y) :
      lo q (g+k) x = lo q (g+k) y ↔ part q g k x = part q g k y := by
    rw [lo_dvd, pow_add, decomp h, part, part, ZMod.intCast_eq_intCast_iff_dvd_sub,
      Int.natCast_pow, mul_dvd_mul_iff_left (by positivity : (q:ℤ)^g ≠ 0)]
  constructor
  · intro h
    have hh := lo_mono h (Nat.le_add_right g k)
    exact ⟨hh, (hr hh).mp h⟩
  · rintro ⟨h,h'⟩
    exact (hr h).mpr h'

theorem lo_succ :
    lo q (g+1) x = lo q (g+1) y ↔
      lo q g x = lo q g y ∧ symbol q g x = symbol q g y := by
  rw [lo_pair]
  rw [part, part, symbol, symbol, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub, pow_one]

theorem symbol_mono (h : lo q k x = lo q k y) (hg : g < k) :
    symbol q g x = symbol q g y :=
  (lo_succ.mp (lo_mono h hg)).2

theorem digit_part (z : ℤ) {i : ℕ} (hi : i < k) :
    digit q i (part q g k z) = symbol q (g+i) z := by
  let a := z / (q:ℤ)^g
  let x := part q g k z
  have hz : lo q k (↑x.val) = lo q k a := by
    rw [lo, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  have h := symbol_mono hz hi
  rw [symbol, symbol, ← Int.natCast_pow, ← Int.natCast_ediv,
    Int.cast_natCast, Int.natCast_pow] at h
  unfold a at h
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add] at h
  exact h

theorem part_move (x z : ℤ) (g k : ℕ) :
    part q g k (x+(q:ℤ)^g*z) = part q g k x + ↑z := by
  have hq := NeZero.pos q
  rw [part, Int.add_mul_ediv_left _ _ (by positivity), Int.cast_add, part]

omit [NeZero q] in
theorem lo_after (x : ℤ) (r i : ℕ) :
    lo q i (x / (q:ℤ)^r) = part q r i x := rfl

omit [NeZero q] in
theorem part_after (x : ℤ) (r i k : ℕ) :
    part q i k (x / (q:ℤ)^r) = part q (r+i) k x := by
  rw [part, Int.ediv_ediv_of_nonneg (by positivity), part, pow_add]

/-- The low remainder term fixes the carry as soon as both lower windows
are known. The noise can be replaced to any sufficient finite precision. -/
theorem affine_pair {r i k : ℕ} {F y : ℤ} (u : ℕ) (x c : ℤ)
    (hF : lo q (r+i+k) F = lo q (r+i+k) ((u:ℤ)*y)) :
    let b := (u:ℤ)*(x % (q:ℤ)^(r+i) + y % (q:ℤ)^(r+i))+c
    let z := ((u:ℤ)*x + F + c)/(q:ℤ)^r
    lo q i z = part q r i b ∧
    part q i k z = (u: ZMod (q^k))*(part q (r+i) k x + part q (r+i) k y) +
                   part q (r+i) k b := by
  intro b z
  let U := (u:ℤ)*(x/(q:ℤ)^(r+i)+y/(q:ℤ)^(r+i))
  have he : (u:ℤ)*x + (u:ℤ)*y + c = b + (q:ℤ)^(r+i)*U := by
    dsimp only [b,U]
    have hx := Int.emod_add_mul_ediv x ((q:ℤ)^(r+i))
    have hy := Int.emod_add_mul_ediv y ((q:ℤ)^(r+i))
    linear_combination - (u:ℤ)*hx - (u:ℤ)*hy
  have hl : lo q (r+i+k) ((u:ℤ)*x + F + c) =
      lo q (r+i+k) (b + (q:ℤ)^(r+i)*U) := by
    rw [← he]
    unfold lo at *
    simp only [Int.cast_add, hF]
  obtain ⟨hle,hupper⟩ := lo_pair.mp hl
  have hshift : lo q (r+i) b = lo q (r+i) (b+(q:ℤ)^(r+i)*U) :=
    lo_dvd.mpr (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)
  dsimp only [z]
  rw [lo_after, part_after]
  refine ⟨(lo_pair.mp (hle.trans hshift.symm)).2, ?_⟩
  rw [hupper, part_move, add_comm]
  dsimp only [U,part]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast]

omit [NeZero q] in
theorem binary_coprime {L : ℕ} (hq : q = 3^L) (a : ℕ) : Nat.Coprime (2^a) q := by
  rw [hq]
  exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _

def normalizeNoise (q m a : ℕ) [NeZero q] (z : ℤ) : ℤ :=
  (↑(((2^a:ℕ) : ZMod (q^m))⁻¹ * ↑z).val : ℤ)

theorem noise_equiv {L : ℕ} (hq : q = 3^L) (a m : ℕ) (z : ℤ) :
    lo q m z = lo q m ((↑(2^a:ℕ):ℤ) * normalizeNoise q m a z) := by
  have h : ((2^a:ℕ) : ZMod (q^m)) * ((2^a:ℕ) : ZMod (q^m))⁻¹ = 1 := by
    have hcop := (binary_coprime hq a).pow_right m
    exact ZMod.coe_mul_inv_eq_one _ hcop
  simp only [lo, normalizeNoise, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ← mul_assoc, h, one_mul]

theorem noise_low {L : ℕ} (hq : q = 3^L) {a m r : ℕ} {x y : ℤ} (hr : r ≤ m) :
    lo q r (normalizeNoise q m a x) = lo q r (normalizeNoise q m a y) ↔
    lo q r x = lo q r y := by
  have hx := lo_mono (noise_equiv hq a m x) hr
  have hy := lo_mono (noise_equiv hq a m y) hr
  rw [hx,hy]
  simp only [lo,Int.cast_mul, Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((binary_coprime hq a).pow_right r)
    |>.mul_right_inj.symm

end
end Collatz.Carry
