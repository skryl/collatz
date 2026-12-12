import Collatz.StrongImageRate
import Collatz.TritPrice

/-!
# A shared schedule for joint images of translated intervals
-/

namespace Collatz.Barrier.Strong.Slope

open Finset Function Trace
open scoped Classical

def AtTime (p b : ℕ) (x : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, b*k ≤ p*t →
    ((jointImage t s k).card:ℝ) ≤ K*x^k

/-- The rank is k, the two blocks each have length 1000 times the quotient
m = k/N, and the time increment is at most B/p per bit. Both the mandatory
and extra reductions of the rank are measured in millionths. -/
structure Schedule (N p B c F A : ℕ) (v e : ℝ) : Prop where
  length : 3000 ≤ N
  limit : A ≤ 70
  units : 0 < p
  step : ∀ k m : ℕ, N*m ≤ k → p*(k+1000*m) ≤ B*k
  cut : ∀ k m : ℕ, k < N*(m+1) → c*k ≤ 2200000*m+3000000
  cap : ∀ k m : ℕ, 0 < m → k < N*(m+1) → F*k ≤ A*m*1000000
  half : 1/2 ≤ v
  upper : 2*v ≤ 2^e
  rate : ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, N*m ≤ k → k < N*(m+1) →
    G ≤ A*m → (((Ico lo (lo+2^k)).filter (HighUntil (k+1000*m) (11*m/5+G))).card:ℝ)
      ≤ K * (2:ℝ)^k * 2^(Trit.charge G) * v^k

/-- A profile with variable compulsory slope allowance. The lower
bound is needed only once the number of blocks reaches twenty. -/
structure Layout (W : ℕ → ℕ) (N p B c F A : ℕ) (v e : ℝ) : Prop where
  length : 3000 ≤ N
  limit : A ≤ 70
  units : 0 < p
  step : ∀ k m : ℕ, N*m ≤ k → p*(k+1000*m) ≤ B*k
  height : ∀ m, 20 ≤ m → 1 ≤ W m ∧ W m ≤ 11*m/5
  cut : ∀ k m : ℕ, k < N*(m+1) → c*k ≤ 1000000*W m+4000000
  cap : ∀ k m : ℕ, 0 < m → k < N*(m+1) → F*k ≤ A*m*1000000
  half : 1/2 ≤ v
  upper : 2*v ≤ 2^e
  rate : ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, N*m ≤ k → k < N*(m+1) →
    G ≤ A*m → (((Ico lo (lo+2^k)).filter (HighUntil (k+1000*m) (W m+G))).card:ℝ)
      ≤ K * (2:ℝ)^k * 2^(Trit.charge G) * v^k

noncomputable def compression (c d : ℕ) : ℝ := 1 - ((c:ℝ)+d)/1000000

private theorem rank_cost {k w c d : ℕ} (hk' : c*k ≤ 1000000*w+4000000)
    (hG : w+d*k/1000000 ≤ k) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((2:ℝ)^a)^(k-(w+d*k/1000000)+1) ≤ 64 * ((2:ℝ)^(a*compression c d))^k := by
  let j := k-(w+d*k/1000000)+1
  have h₁ : 1000000*j + c*k + d*k ≤ 1000000*k + 6000000 := by unfold j; omega
  have h₂ : (1000000:ℝ)*j + (c:ℝ)*k + d*(k:ℝ) ≤ 1000000*k + 6000000 := by exact_mod_cast h₁
  have h₄ : a*(j:ℝ) ≤ 6 + a*compression c d*k := by
    unfold compression
    linarith only [ha', mul_le_mul_of_nonneg_left h₂ ha]
  rw [← Real.rpow_mul_natCast, ← Real.rpow_mul_natCast,
    show (64:ℝ) = (2:ℝ)^(6:ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h₄
  all_goals norm_num

variable {N p B c F A : ℕ} {v e : ℝ}

theorem Layout.step_at {U : ℕ → ℕ} (z : Layout U N p B c F A v e) {b d : ℕ} {a x : ℝ}
    (hi : AtTime p b (2^a)) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : d ≤ F) (hx : (2*v) * 2^(3*(d:ℝ)/4000000) ≤ x)
    (hx' : (2:ℝ)^(a*compression c d) < x) : AtTime p (b+B) x := by
  obtain ⟨C,hC,hc⟩ := z.rate
  have hv₂ : 1 ≤ 2*v := by linarith only [z.half]
  have hv₀ : 0 < v := by linarith only [z.half]
  obtain ⟨D,hD,hd'⟩ := hi
  obtain ⟨E,hE,he⟩ := absorb _ _ (by positivity) hx' 2
  have h₀ : (1:ℝ) ≤ 2^(3*(d:ℝ)/4000000) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hxpos : 1 ≤ x := le_trans (one_le_mul_of_one_le_of_one_le hv₂ h₀) hx
  have hv : 0 < x := by linarith only [hxpos]
  let H := (2:ℝ)^(N*20)
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H+(2*C+256*D*E), by positivity, ?_⟩
  intro k s t ht
  rw [add_mul H]
  let m := k/N
  let G := d*k/1000000
  let L := k+1000*m
  let W := U m+G
  have hN : 0 < N := lt_of_lt_of_le (by decide) z.length
  have hk : N*m ≤ k := Nat.mul_div_le _ _
  have hk' : k < N*(m+1) := by
    unfold m
    rw [Nat.mul_comm N]
    exact (Nat.div_lt_iff_lt_mul hN).mp (by omega)
  have hkm := (Nat.mul_le_mul_right m z.length).trans hk
  by_cases hsmall : m < 20
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hc' : (jointImage t s k).card ≤ 2^k := card_image_le.trans (by simp)
    apply (Nat.cast_le (α := ℝ) |>.mpr hc').trans
    push_cast
    have hs : k ≤ N*20 := hk'.le.trans (Nat.mul_le_mul_left N (by omega))
    apply (show (2:ℝ)^k ≤ H from pow_le_pow_right₀ (by norm_num) (by omega : k ≤ N*20)).trans
    exact le_mul_of_one_le_right hH.le (one_le_pow₀ hxpos)
  have hG : G ≤ A*m := by
    have := (Nat.mul_le_mul_right k hd).trans (z.cap k m (by omega) hk')
    unfold G
    omega
  have hG' := hG.trans (Nat.mul_le_mul_right m z.limit)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [add_mul (2*C)]
  rw [Nat.add_mul] at ht
  have ht' : L ≤ t :=
    Nat.le_of_mul_le_mul_left ((z.step k m hk).trans (by omega)) z.units
  obtain ⟨hu₁,hu₂⟩ := z.height m (by omega)
  have hw : W ≤ k := by unfold W; omega
  have he' (v u : ℕ) (hv' : t ≤ v + L) :
      ((jointImage v u (k-W+1)).card:ℝ) ≤ D*((2:ℝ)^a)^(k-W+1) := by
    apply hd'
    have hxv := Nat.mul_le_mul_left p hv'
    rw [Nat.mul_add] at hxv
    have htime : p*L ≤ B*k := z.step k m hk
    exact (Nat.mul_le_mul_left b (show k-W+1 ≤ k by unfold W; omega)).trans (by omega)
  apply (image_step_flex (s := s) (k := k) (L := L) (D := W)
    (by unfold L W; omega) hw ht' he').trans
  apply add_le_add
  · apply (hc k m G s hk hk' hG).trans
    have h₁ : 4000000*Trit.charge G ≤ 4000000 + 3*(d*k) := by
      unfold Trit.charge G
      omega
    have h₂ : (4000000:ℝ)*Trit.charge G ≤ 4000000 + 3*(d*(k:ℝ)) := by exact_mod_cast h₁
    have h₃ : (2:ℝ)^(Trit.charge G) ≤ 2*(2^(3*(d:ℝ)/4000000))^k := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast,
        mul_comm (2:ℝ) ((2:ℝ)^(_ * _ : ℝ)), ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h₂])
    calc
      _ ≤ C * (2:ℝ)^k * (2*(2^(3*(d:ℝ)/4000000))^k) * v^k := by gcongr
      _ = 2*C * ((2*v) * 2^(3*(d:ℝ)/4000000))^k := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr
  · have hl : ((L+1:ℕ):ℝ) ≤ 2*((k:ℝ)+1) := by
      exact_mod_cast (show L+1 ≤ 2*(k+1) by unfold L; omega)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2)
      (mul_le_mul_of_nonneg_left (rank_cost (d := d) (z.cut k m hk') hw ha ha') hD.le)
      (by positivity) (by positivity)).trans
    calc
      _ = 256*D*(((k:ℝ)+1)^2 * ((2:ℝ)^(a*compression c d))^k) := by ring
      _ ≤ 256*D*(E*x^k) := mul_le_mul_of_nonneg_left (he k) (by positivity)
      _ = _ := by ring

private theorem Schedule.layout (z : Schedule N p B c F A v e) :
    Layout (fun m => 11*m/5) N p B c F A v e := by
  refine ⟨z.length,z.limit,z.units,z.step,?_,?_,z.cap,z.half,z.upper,z.rate⟩
  · intro m hm
    omega
  · intro k m hk
    have := z.cut k m hk
    omega

theorem Schedule.step_at (z : Schedule N p B c F A v e) {b d : ℕ} {a x : ℝ}
    (hi : AtTime p b (2^a)) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : d ≤ F) (hx : (2*v) * 2^(3*(d:ℝ)/4000000) ≤ x)
    (hx' : (2:ℝ)^(a*compression c d) < x) : AtTime p (b+B) x :=
  z.layout.step_at hi ha ha' hd hx hx'

theorem start (p j : ℕ) (hp : 0 < p) (a : ℝ)
    (ha : 21374/22500 + 1126/22500 * (7/20:ℝ)^j ≤ a) :
    AtTime p (p*j) ((2:ℝ)^a) := by
  refine ⟨8^j, by positivity, fun k s t ht => ?_⟩
  rw [Nat.mul_assoc] at ht
  apply (jointImage_rounds j s k t (Nat.le_of_mul_le_mul_left ht hp)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k))

theorem Layout.next {U : ℕ → ℕ} (z : Layout U N p B c F A v e)
    {b d : ℕ} {a a' : ℝ} (hi : AtTime p b ((2:ℝ)^a))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : d ≤ F)
    (hx : e+3*(d:ℝ)/4000000 ≤ a') (hg : a*compression c d < a') :
    AtTime p (b+B) ((2:ℝ)^a') := by
  refine z.step_at hi ha ha' hd ?_ (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hg)
  apply (mul_le_mul_of_nonneg_right z.upper (by positivity :
    (0:ℝ) ≤ 2^(3*(d:ℝ)/4000000))).trans
  rw [← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx

theorem Schedule.next (z : Schedule N p B c F A v e)
    {b d : ℕ} {a a' : ℝ} (hi : AtTime p b ((2:ℝ)^a))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : d ≤ F)
    (hx : e+3*(d:ℝ)/4000000 ≤ a') (hg : a*compression c d < a') :
    AtTime p (b+B) ((2:ℝ)^a') :=
  z.layout.next hi ha ha' hd hx hg

/-- Enclose a rational base by powers of two. The intermediate
bounds keep the integer checks small even at millionth precision. -/
theorem image_band (v a b x y : ℝ) (r s l u : ℕ)
    (hv : 0 < v) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hr : r+52000+l = 1000000) (hs : s+52000+u = 1000000)
    (h₁ : a ≤ v^200*2^10) (h₂ : v^200*2^10 ≤ b)
    (h₃ : x ≤ a^50*2^20) (h₄ : b^50*2^20 ≤ y)
    (h₅ : 1 ≤ x^100*2^l) (h₆ : y^100*2^u < 1) :
    (2:ℝ)^((r:ℝ)/1000000) ≤ 2*v ∧ 2*v < (2:ℝ)^((s:ℝ)/1000000) := by
  let z := (v^200*2^10)^50*2^20
  have hz : 0 < z := by unfold z; positivity
  have low : (1:ℝ) ≤ z^100*2^l := h₅.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (h₃.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h₁ _) (by positivity))) _) (by positivity))
  have high : z^100*2^u < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)).trans h₄)
      _) (by positivity)) h₆
  have normalize (m j : ℕ) (h : m+52000+j = 1000000) :
      (2:ℝ)^m * (z^100*2^j) = (2*v)^1000000 := by
    unfold z
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
      mul_assoc (v^_), ← pow_add, mul_pow, mul_comm (v^_),
      mul_right_comm _ (v^_), ← pow_add, ← mul_assoc, ← pow_add,
      show m + (10 * (50 * 100) + 20 * 100 + j) = 1000000 by omega]
  have power (m : ℕ) : ((2:ℝ)^((m:ℝ)/1000000))^1000000 = 2^m := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (m:ℝ)/1000000 * (1000000:ℕ) = m by norm_num, Real.rpow_natCast]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 1000000 ≠ (0:ℕ)) (by positivity)
    rw [power, ← normalize r l hr]
    exact le_mul_of_one_le_right (by positivity) low
  · apply lt_of_pow_lt_pow_left₀ 1000000 (by positivity)
    rw [power, ← normalize s u hs]
    exact mul_lt_of_lt_one_right (by positivity) high

end Collatz.Barrier.Strong.Slope
