import Collatz.StrongImageRate
import Collatz.YStage

/-!
# Three translated slope tests with successively smaller extra deficits
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function Trace
open scoped Classical


/-- The coefficient of time is expressed in units of one hundred twenty-first
of the initial binary rank. -/
def AtTime (b : ℕ) (x : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, b*k ≤ 121*t →
    ((jointImage t s k).card:ℝ) ≤ K*x^k

private theorem upper_base : (1930748/1000000:ℝ) < (2:ℝ)^(94916/100000:ℝ) := by
  have h : (965374/1000000:ℝ) * (2:ℝ)^(1271/25000:ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain
  have g := mul_lt_mul_of_pos_left h (show (0:ℝ) < 2 by norm_num)
  rw [← mul_assoc, show (2:ℝ)*(965374/1000000) = 1930748/1000000 by norm_num,
    mul_one] at g
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2:ℝ)^(1271/25000:ℝ) by positivity)
  rwa [← Real.rpow_add (by norm_num), show (94916/100000:ℝ)+1271/25000 = 1 by norm_num,
    Real.rpow_one]

private theorem lower_base : (2:ℝ)^(94915/100000:ℝ) ≤ (1930748/1000000:ℝ) := by
  let v : ℝ := 965374/1000000
  have hv : 0 < v := by unfold v; norm_num
  have h₁ : (98842/100000:ℝ) ≤ v^20*2 := by unfold v; norm_num
  have h₂ : (233/1000:ℝ) ≤ (98842/100000:ℝ)^125 := by norm_num
  have h₃ : (1:ℝ) ≤ (233/1000:ℝ)^8*2^17 := by norm_num
  have h₄ : (1:ℝ) ≤ ((v^20*2)^125)^8 * 2^17 := h₃.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (h₂.trans (pow_le_pow_left₀ (by norm_num) h₁ _)) _) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 20000 ≠ (0:ℕ)) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show 94915/100000 * (20000:ℕ) = ((18983:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (1930748/1000000:ℝ) = 2*v by unfold v; norm_num]
  calc
    _ = (2:ℝ)^18983 * 1 := by rw [mul_one]
    _ ≤ (2:ℝ)^18983 * (((v^20*2)^125)^8 * 2^17) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by
      rw [← pow_mul, mul_pow, ← pow_mul v, mul_pow, mul_comm (v^_),
        mul_right_comm _ (v^_), ← pow_add, ← mul_assoc, ← pow_add]

noncomputable def compression (d : ℕ) : ℝ := 1 - (181+(d:ℝ))/1000000

private theorem rank_cost {k m d : ℕ} (hk' : k < 12100*(m+1))
    (hG : 11*m/5+d*k/1000000 ≤ k) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((2:ℝ)^a)^(k-(11*m/5+d*k/1000000)+1) ≤ 64 * ((2:ℝ)^(a*compression d))^k := by
  let j := k-(11*m/5+d*k/1000000)+1
  have h₁ : 1000000*j + 181*k + d*k ≤ 1000000*k + 6000000 := by unfold j; omega
  have h₂ : (1000000:ℝ)*j + 181*k + d*(k:ℝ) ≤ 1000000*k + 6000000 := by exact_mod_cast h₁
  have h₄ : a*(j:ℝ) ≤ 6 + a*compression d*k := by
    unfold compression
    linarith only [ha', mul_le_mul_of_nonneg_left h₂ ha]
  rw [← Real.rpow_mul_natCast, ← Real.rpow_mul_natCast,
    show (64:ℝ) = (2:ℝ)^(6:ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h₄
  all_goals norm_num

private theorem image_step_at {b d : ℕ} {a x : ℝ}
    (hi : AtTime b (2^a)) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : d ≤ 500) (hx : (1930748/1000000:ℝ) * 2^((d:ℝ)/1000000) ≤ x)
    (hx' : (2:ℝ)^(a*compression d) < x) : AtTime (b+131) x := by
  obtain ⟨C,hC,hc⟩ := uniform
  obtain ⟨D,hD,hd'⟩ := hi
  obtain ⟨E,hE,he⟩ := absorb _ _ (by positivity) hx' 2
  have h₀ : (1:ℝ) ≤ 2^((d:ℝ)/1000000) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hxpos : 1 ≤ x := le_trans (one_le_mul_of_one_le_of_one_le (by norm_num) h₀) hx
  have hv : 0 < x := by linarith only [hxpos]
  let H := (2:ℝ)^12100
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H+(C+256*D*E), by positivity, ?_⟩
  intro k s t ht
  rw [add_mul H]
  let m := k/12100
  let G := d*k/1000000
  let L := k+1000*m
  let W := 11*m/5+G
  have hk : 12100*m ≤ k := by unfold m; omega
  have hk' : k < 12100*(m+1) := by unfold m; omega
  by_cases hsmall : m = 0
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hc' : (jointImage t s k).card ≤ 2^k := card_image_le.trans (by simp)
    apply (Nat.cast_le (α := ℝ) |>.mpr hc').trans
    push_cast
    apply (show (2:ℝ)^k ≤ H from pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 12100)).trans
    exact le_mul_of_one_le_right hH.le (one_le_pow₀ hxpos)
  have hG : G ≤ 70*m := by
    have := Nat.mul_le_mul_right k hd
    unfold G
    omega
  apply le_add_of_nonneg_of_le (by positivity)
  rw [add_mul C]
  rw [Nat.add_mul] at ht
  have ht' : L ≤ t := by unfold L; omega
  have hw : W ≤ k := by unfold W; omega
  have he' (v u : ℕ) (hv' : t ≤ v + L) :
      ((jointImage v u (k-W+1)).card:ℝ) ≤ D*((2:ℝ)^a)^(k-W+1) := by
    apply hd'
    unfold L at hv'
    exact (Nat.mul_le_mul_left b (show k-W+1 ≤ k by unfold W; omega)).trans (by omega)
  apply (image_step_flex (s := s) (k := k) (L := L) (D := W)
    (by unfold L W; omega) hw ht' he').trans
  apply add_le_add
  · apply (hc k m G s hk hk' hG).trans
    have h₁ : 1000000*G ≤ d*k := Nat.mul_div_le _ _
    have h₂ : (1000000:ℝ)*G ≤ d*(k:ℝ) := by exact_mod_cast h₁
    have h₃ : (2:ℝ)^G ≤ (2^((d:ℝ)/1000000))^k := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h₂])
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx k) hC.le)
    rw [mul_pow (1930748/1000000:ℝ), show (1930748/1000000:ℝ) = 2*(965374/1000000) by norm_num,
      mul_pow, mul_right_comm (_ * (2:ℝ)^k) ((2:ℝ)^G)]
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)) hC.le
  · have hl : ((L+1:ℕ):ℝ) ≤ 2*((k:ℝ)+1) := by
      exact_mod_cast (show L+1 ≤ 2*(k+1) by unfold L; omega)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2)
      (mul_le_mul_of_nonneg_left (rank_cost (d := d) hk' hw ha ha') hD.le)
      (by positivity) (by positivity)).trans
    calc
      _ = 256*D*(((k:ℝ)+1)^2 * ((2:ℝ)^(a*compression d))^k) := by ring
      _ ≤ 256*D*(E*x^k) := mul_le_mul_of_nonneg_left (he k) (by positivity)
      _ = _ := by ring

private theorem start : AtTime 605 ((2:ℝ)^(950219/1000000:ℝ)) := by
  refine ⟨8^5, by positivity, fun k s t ht => ?_⟩
  apply (jointImage_rounds 5 s k t (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)

private theorem one_step {b d : ℕ} {a a' : ℝ} (hi : AtTime b ((2:ℝ)^a))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : d ≤ 500)
    (hx : 94916/100000+(d:ℝ)/1000000 ≤ a') (hg : a*compression d < a') :
    AtTime (b+131) ((2:ℝ)^a') := by
  refine image_step_at hi ha ha' hd ?_ (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hg)
  apply (mul_le_mul_of_nonneg_right upper_base.le (by positivity :
    (0:ℝ) ≤ 2^((d:ℝ)/1000000))).trans
  rw [← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx

/-- Five binary rounds and three slope tests. -/
theorem image_rate : AtTime 998 (1930748/1000000) := by
  have h₁ := one_step (d := 455) (a' := 949616/1000000) start (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [compression])
  have h₂ := one_step (d := 145) (a' := 949307/1000000) h₁ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [compression])
  apply image_step_at (d := 0) h₂ (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [compression])).trans_le lower_base

theorem images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 998*k ≤ 121*t →
      ((jointImage t s k).card:ℝ) ≤ K*(1930748/1000000:ℝ)^k := image_rate

theorem image_exponent : (1930748/1000000:ℝ) < (2:ℝ)^(94916/100000:ℝ) := upper_base

theorem image_min : (2:ℝ)^(94915/100000:ℝ) ≤ (1930748/1000000:ℝ) := lower_base

end Collatz.Barrier.Strong.Y
