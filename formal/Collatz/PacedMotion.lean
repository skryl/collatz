import Collatz.PacedFinite
import Collatz.BarrierExcursion

/-!
# Local stages with a rank-dependent slope allowance

The extra gap `q - R` supplies a factor `z^(q-R)` in the stage
estimate. Spend this on `(q-R)/20` bits of extra descent.
An optional further allowance of `R/w` costs a factor `2^(1/w)`
in the base of the estimate. Division by zero gives the version
with no extra cost.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset Function Collatz.Descent
open scoped Classical

/-- Two translated tests with different lengths per rank. -/
inductive Mode where
  | full
  | short

def Mode.width : Mode → ℕ
  | .full => 14000
  | .short => 12100

def Mode.extra : Mode → ℕ
  | .full => 14
  | .short => 12

def Mode.divisor : Mode → ℕ
  | .full => 6400
  | .short => 5550

/-- A translated homogeneous bound with a variable slope allowance. -/
def Flexible (u : Mode) (z : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, u.width*m ≤ k → k < u.width*(m+1) → G ≤ 70*m →
    (((Ico lo (lo+2^k)).filter fun n => ∀ i ≤ k+1000*m,
      2^i ≤ 3^oddInputs i n * 2^(11*m/5+G)).card:ℝ) ≤ K*2^k*2^G*z^k

def reserve (u : Mode) (w R : ℕ) := 20*(R/u.divisor+R/w-1)

/-- The local schedule starts at most 2R/N bits above R. The
parameter b bounds the number of stages and BR the total time. -/
structure Budget where
  mode : Mode
  w : ℕ
  N : ℕ
  b : ℕ
  B : ℕ
  width : 1600 ≤ w ∨ w = 0
  lift : 24 ≤ N
  room : 2 ≤ B
  starts : ∀ R ≥ 10000000, 19^b*(2*R/N+reserve mode w R) ≤ 20^b*reserve mode w R
  time : ∀ R ≥ 10000000, ∀ Q ≤ R+2*R/N, b*(Q+Q/mode.extra) ≤ B*R

/-- The one-step rule at a fixed target. Only the duration, the drop
and the room condition of this auxiliary scheme enter the proof. -/
noncomputable def motion (c : Budget) (R : ℕ) : Scheme where
  liftRank r := r
  stage r := r
  budget _ := 0
  duration q := q + q/c.mode.extra
  drop q := q/c.mode.divisor + (q-R)/20 + min q R/c.w
  localBase := 1
  base := 1
  base_ge := by norm_num
  local_pos := one_pos
  local_le := le_rfl
  scales := by intro r; omega
  duration_mono := by
    intro x y h
    exact Nat.add_le_add h (Nat.div_le_div_right h)
  drop_mono := by
    intro x y h
    have := Nat.div_le_div_right (min_le_min h (le_refl R)) (c := c.w)
    dsimp
    have hg : x/c.mode.divisor ≤ y/c.mode.divisor := Nat.div_le_div_right h
    omega
  room := by
    intro q h
    have hv : min q R / c.w ≤ q/1600 := by
      rcases c.width with hc | hc
      · exact (Nat.div_le_div_right (min_le_left q R)).trans (Nat.div_le_div_left hc (by decide))
      rw [hc, Nat.div_zero]
      omega
    have := Nat.zero_le (min q R/c.w)
    cases c.mode <;> simp only [Mode.divisor,Mode.extra] <;> omega
  rounds := by intro r hr Q hQ; exact ⟨0, by simp, by simp [Nat.sub_eq_zero_of_le hQ]⟩

def Budget.floorRank (c : Budget) (R : ℕ) := R + 2*R/c.N

private theorem allowance (c : Budget) {k R : ℕ} (hl : R < k) (hu : k ≤ c.floorRank R) :
    (k-R)/20 + R/c.w ≤ k/206 := by
  have hg : R/c.w ≤ R/1600 := by
    rcases c.width with hc | hc
    · exact Nat.div_le_div_left hc (by decide)
    rw [hc, Nat.div_zero]
    omega
  have ht : 2*R/c.N ≤ 2*R/24 := Nat.div_le_div_left c.lift (by decide)
  unfold Budget.floorRank at hu
  omega

private theorem tall (c : Budget) {k m R n : ℕ} (hR : 10000000 ≤ R) (hl : R < k)
    (hu : k ≤ c.floorRank R) (hk : c.mode.width*m ≤ k) (hk' : k < c.mode.width*(m+1))
    (hn : n ∈ blocked (motion c R) k) :
    ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(11*m/5+((k-R)/20+R/c.w)) := by
  intro i hi
  obtain ⟨hmem, hp⟩ := mem_filter.mp hn
  have hle := (mem_Icc.mp hmem).2
  let d := k/c.mode.divisor + (k-R)/20 + R/c.w
  have he := allowance c hl hu
  have hz : 2^(k-d) < shortcut^[i] n := by
    specialize hp i (by
      dsimp [motion]
      cases e : c.mode <;> simp only [e,Mode.extra,Mode.width] at hk ⊢ <;> omega)
    simpa only [motion, min_eq_right hl.le] using hp
  have h₀ : 8*i ≤ 5*(i+(k-d)-1) ∧ 1 ≤ i+(k-d) ∧
      k-(11*m/5+((k-R)/20+R/c.w)) + i ≤ i+(k-d)-1 := by
    dsimp [d]
    cases hm : c.mode <;> simp only [hm,Mode.width,Mode.divisor] at hk hk' ⊢ <;> omega
  let e := i+(k-d)-1
  have ho : offset i n < 2^e :=
    (short_offset i n).trans_le (three_pow (by unfold e; omega))
  have hs : 2^e*2 < 3^oddInputs i n * n + offset i n := by
    rw [offset_eq, ← pow_succ, show e+1 = i+(k-d) by unfold e; omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hz (by positivity)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(k-(11*m/5+((k-R)/20+R/c.w))) by positivity)
  calc
    _ ≤ 2^e := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold e; omega)
    _ ≤ 3^oddInputs i n * n := by omega
    _ ≤ 3^oddInputs i n * 2^k := Nat.mul_le_mul_left _ hle
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by cases hm : c.mode <;> simp only [hm,Mode.width] at hk <;> omega)]

noncomputable def Budget.price (c : Budget) (z : ℝ) := z * (2:ℝ)^(1/(c.w:ℝ))

private theorem pay_extra (w R : ℕ) :
    (2:ℝ)^(R/w) ≤ ((2:ℝ)^(1/(w:ℝ)))^R := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2:ℝ)^(1/(w:ℝ))),
    ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  by_cases hw : w = 0
  · simp [hw]
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self R w)

theorem blocked_variable (c : Budget) {z : ℝ} (h : Flexible c.mode z) (hz : 0 < z) (ht : 2*z^20 ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ k, R < k → k ≤ c.floorRank R →
      ((blocked (motion c R) k).card:ℝ) ≤ K*2^k*(c.price z)^R := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro R hR k hl hu
  let m := k/c.mode.width
  let G := (k-R)/20
  have hk : c.mode.width*m ≤ k := Nat.mul_div_le _ _
  have hk' : k < c.mode.width*(m+1) := Nat.lt_mul_div_succ _ (by cases c.mode <;> decide)
  have hg : G+R/c.w ≤ 70*m := by
    have := allowance c hl hu
    dsimp [G]
    cases hm : c.mode <;> simp only [hm,Mode.width] at hk' <;> omega
  have hb := h k m (G+R/c.w) 1 hk hk' hg
  apply le_trans _ (hb.trans _)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,by omega⟩,tall c hR hl hu hk hk' hn⟩
  have hz' : z ≤ 1 := by
    by_contra! hc
    linarith [one_le_pow₀ hc.le (n := 20)]
  calc
    _ ≤ K * 2^k * 2^(G+R/c.w) * z^(R+20*G) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hz.le hz' (by dsimp [G]; omega)) (by positivity)
    _ = K * 2^k * (z^R * 2^(R/c.w)) * (2 * z^20)^G := by
      rw [pow_add, pow_add, pow_mul, mul_pow]
      ring
    _ ≤ K * 2^k * (z^R * 2^(R/c.w)) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ht)
    _ ≤ _ := by
      rw [Budget.price, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pay_extra c.w R) (by positivity)) (by positivity)

end Collatz.Barrier.Plan.Paced
