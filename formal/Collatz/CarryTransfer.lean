import Collatz.CarryRestart
import Collatz.CarryFirst

/-!
# From an average minimum to a uniform inverse word

The first digit in the return-block process controls the expected cost
of the next block. A mean defect bound therefore suffices to extract
one inexpensive word at each supplied root, uniformly in the root.
-/

namespace Collatz.Carry

open Finset Filter
noncomputable section
namespace Return

private theorem sum_residues (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    (∑ i : ZMod q, f i.val) = ∑ i ∈ range q, f i := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => exact Fin.sum_univ_eq_sum_range f _

private theorem repeat_sum (p k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (p*k), f (i%p)) = k * ∑ i ∈ range p, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hi)]

def fee (n : ℕ) (x : ZMod (radix n)) : ℝ := toll n x.val

theorem fee_cast (n z : ℕ) : fee n ((z : ℤ) : ZMod (radix n)) = toll n z := by
  rw [fee, Int.cast_natCast, ZMod.val_natCast, toll_mod]

private theorem fee_mean (n : ℕ) {U : ℝ}
    (h : (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * U) :
    (∑ x, fee n x) / (radix n : ℝ) ≤ U + 12 := by
  have hr : 0 < (radix n : ℝ) := by unfold radix; positivity
  apply (div_le_iff₀ hr).mpr
  rw [show (∑ x, fee n x) = ∑ i ∈ range (radix n), (toll n i : ℝ)
    from sum_residues _ (fun i => toll n i)]
  simp only [toll, Nat.cast_add, Nat.cast_ofNat, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul]
  unfold radix
  rw [pow_succ, repeat_sum _ _ (fun i => minCost n (3*i+2))]
  push_cast
  linarith only [h]

def outlay (n z j : ℕ) : ℝ :=
  (coin j).expct (fun t => (toll n (play (child n) j z t) : ℝ))

private theorem outlay_le (n z j : ℕ) {U : ℝ}
    (h : (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * U) :
    outlay n z j ≤ U + 12 + 2*(4*n+12:ℝ)*first (radix n) (stage n z j) := by
  have hb : ∀ x, fee n x ∈ Set.Icc (0:ℝ) (4*n+12) := by
    intro x
    exact ⟨Nat.cast_nonneg _, by unfold fee; exact_mod_cast toll_le n x.val⟩
  have hh := first_cost (stage n z j) (fee n) _ hb
  refine le_trans ?_ (add_le_add (fee_mean n h) (le_refl _))
  convert hh using 1
  change _ = (coin j).expct (fun t => fee n (↑(play (child n) j z t : ℤ)))
  simp only [fee_cast, outlay]

private theorem outlay_mean (n z r : ℕ) {U : ℝ}
    (h : (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * U)
    (hr : 0 < r)
    (hb : mean r (fun j => first (radix n) (stage n z j)) ≤ 1 / (2*(4*n+12:ℝ))) :
    mean r (outlay n z) ≤ U + 13 := by
  refine (mean_mono (fun j => outlay_le n z j h)).trans ?_
  rw [mean_add, mean_const hr, mean_mul]
  have hc : 0 < 2*(4*n+12:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hb hc.le, mul_one_div_cancel hc.ne']

private def paid (n z r : ℕ) : ℝ :=
  (coin r).expct (fun t => ((segment n r z t).sum : ℝ))

private theorem paid_succ (n z r : ℕ) :
    paid n z (r+1) ≤ toll n z +
      (paid n (child n z false) r + paid n (child n z true) r) / 2 := by
  unfold paid
  rw [coin_succ]
  simp only [segment, List.sum_append, Nat.cast_add, Law.add, Law.const]
  have h₀ := Nat.cast_le (α := ℝ) |>.mpr (word_cost n z false)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (word_cost n z true)
  linarith

private theorem paid_le (n z r : ℕ) : paid n z r ≤ ∑ j ∈ range r, outlay n z j := by
  induction r generalizing z with
  | zero => simp [paid, segment]
  | succ r ih =>
    refine (paid_succ n z r).trans ?_
    rw [sum_range_succ', add_comm]
    have hout : ∀ j, outlay n z (j+1) =
        (outlay n (child n z false) j + outlay n (child n z true) j) / 2 := by
      intro j
      exact coin_succ j (fun t => (toll n (play (child n) (j+1) z t) : ℝ))
    simp_rw [hout]
    rw [← sum_div, sum_add_distrib]
    have hzero : outlay n z 0 = toll n z := by simp [outlay, play]
    linarith only [ih (child n z false), ih (child n z true), hzero]

/-- A transfer at one prescribed number of blocks. Only the one-digit
defect of the return-block process is needed here. -/
theorem minCost_return (n z r : ℕ) {U : ℝ}
    (h : (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * U)
    (hr : 0 < r)
    (hb : mean r (fun j => first (radix n) (stage n z j)) ≤ 1 / (2*(4*n+12:ℝ))) :
    (minCost ((n+1)*r) (3*z+2) : ℝ) ≤ (U+13)*r := by
  have ha := (div_le_iff₀ (show (0:ℝ) < r by positivity)).mp (outlay_mean n z r h hr hb)
  refine le_trans ?_ ((paid_le n z r).trans ha)
  rw [← (coin r).const ((minCost ((n+1)*r) (3*z+2) : ℝ))]
  apply (coin r).mono
  intro t
  apply Nat.cast_le.mpr
  apply minCost_le_of_within
  have hs := segment_affine n r z t
  rw [radix, ← pow_mul, ← segment_length n r z t] at hs
  rw [← segment_length n r z t]
  exact within_of_code (segment_pos _ _ _ _) (by omega) hs

end Return

theorem Within.mono {n s t x : ℕ} (h : Within n s x) (hst : s ≤ t) :
    Within n t x := by
  induction n generalizing s t x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨e, y, he, hs, hxy, hy⟩ := h
    exact ⟨e, y, he, hs.trans hst, hxy, ih hy (Nat.sub_le_sub_right hst e)⟩

theorem Within.extend {n s x : ℕ} (h : Within n s x) (k : ℕ) :
    Within (n+k) (s+4*k) x := by
  induction n generalizing s x with
  | zero =>
    rw [zero_add]
    exact (within_minCost k x h).mono ((minCost_le_four k x).trans (Nat.le_add_left _ _))
  | succ n ih =>
    obtain ⟨e, y, he, hs, hxy, hy⟩ := h
    rw [Nat.succ_add]
    refine ⟨e, y, he, by omega, hxy, ?_⟩
    exact (ih hy).mono (by omega)

theorem worst_le_of_minCost (N : ℕ) {B : ℝ}
    (h : ∀ x : ℕ, x % 3 ≠ 0 → (minCost N x : ℝ) ≤ B) : (worst N : ℝ) ≤ B := by
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans (h 1 (by decide))
  have hw : worst N ≤ ⌊B⌋₊ := by
    apply worst_le
    intro x hx
    exact (within_minCost N x hx).mono (Nat.le_floor (h x hx))
  exact (Nat.cast_le.mpr hw).trans (Nat.floor_le hB)

namespace Return

theorem worst_return (n r k : ℕ) {U : ℝ}
    (h : (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * U)
    (hr : 0 < r)
    (hb : ∀ z, mean r (fun j => first (radix n) (stage n z j)) ≤ 1 / (2*(4*n+12:ℝ))) :
    (worst ((n+1)*r+k+1) : ℝ) ≤ (U+13)*r+4*k+6 := by
  apply worst_le_of_minCost
  intro x hx
  obtain ⟨e, z, he, h₆, hxy⟩ := enter hx
  let s := minCost ((n+1)*r) (3*z+2)
  have hw : Within ((n+1)*r+k+1) (s+4*k+6) x := by
    refine ⟨e, 3*z+2, he, by omega, hxy, ?_⟩
    exact ((within_minCost ((n+1)*r) (3*z+2) (by omega)).extend k).mono (by dsimp [s]; omega)
  apply (Nat.cast_le.mpr (minCost_le_of_within hw)).trans
  push_cast
  exact add_le_add (add_le_add (minCost_return n z r h hr (hb z)) le_rfl) le_rfl

/-- The sole input from the carry averaging theorem. The threshold
must be independent of the initially supplied root. -/
def Equidistributed : Prop :=
  ∀ n : ℕ, ∃ r₀ : ℕ, ∀ z r, r₀ ≤ r →
    mean r (fun j => first (radix n) (stage n z j)) ≤ 1 / (2*(4*n+12:ℝ))

theorem eventual_worst (heq : Equidistributed) (n : ℕ) {U R : ℝ}
    (h : (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * U)
    (hR : 0 ≤ R) (hu : U + 13 ≤ R * (n+1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (worst N : ℝ) / N ≤ R + ε := by
  obtain ⟨r₀, h₀⟩ := heq n
  obtain ⟨b, hb⟩ := exists_nat_gt ((4*n+6:ℝ)/ε)
  apply eventually_atTop.mpr
  refine ⟨max b ((n+1)*(r₀+1)+1), fun N hN => ?_⟩
  obtain ⟨hbN, hrN⟩ := max_le_iff.mp hN
  let r := (N-1)/(n+1)
  let k := (N-1)%(n+1)
  have hr : r₀+1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hk : k ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hn : (n+1)*r+k+1 = N := by
    dsimp [r,k]
    have := Nat.mod_add_div (N-1) (n+1)
    omega
  have hp : 0 < N := by omega
  have hw := worst_return n r k h (by omega) (fun z => h₀ z r (by omega))
  rw [hn] at hw
  apply (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
  apply hw.trans
  have hd : ((n:ℝ)+1)*r ≤ N := by exact_mod_cast (show (n+1)*r ≤ N by omega)
  have hε := (div_lt_iff₀ he).mp (hb.trans_le (Nat.cast_le.mpr hbN))
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left hd hR, hε, hk']

/-- Arbitrarily long words with a mean bound over roots in class two. -/
def CheapInMean : Prop :=
  ∀ {L A : ℕ}, Admissible L A → ∀ ε : ℝ, 0 < ε → ∀ n₀ : ℕ,
    ∃ n : ℕ, n₀ ≤ n ∧
      (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * (A/(L:ℝ)+ε) * n

/-- The two stochastic inputs imply the entire rational cut for the
worst minimum on actual integer roots. -/
theorem finite_tests (heq : Equidistributed) (hmean : CheapInMean) :
    FiniteTests worst := by
  refine ⟨fun _ _ _ h => worst_lower h, ?_⟩
  intro L A ha ε he
  have he₄ : 0 < ε/4 := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (13/(ε/4))
  obtain ⟨n, hn, h⟩ := hmean ha (ε/4) he₄ n₀
  have hk := (div_lt_iff₀ he₄).mp (hn₀.trans_le (Nat.cast_le.mpr hn))
  rw [mul_assoc] at h
  have hn' : (0:ℝ) ≤ A/(L:ℝ) := by positivity
  have hu : (A/(L:ℝ)+ε/4)*n + 13 ≤ (A/(L:ℝ)+ε/2)*(n+1) := by
    linarith only [hk, hn', he]
  have ht := eventual_worst heq n h (by positivity) hu (half_pos he)
  rw [add_assoc, add_halves] at ht
  exact ht

theorem worst_limit_of_inputs (heq : Equidistributed) (hmean : CheapInMean)
    {x : ℝ} (hx : 1 < x) (he : entropy x = Real.log 3) :
    Tendsto (fun n : ℕ => (worst n : ℝ)/n) atTop (nhds x) :=
  entropy_limit (finite_tests heq hmean) hx he

end Return
end

end Collatz.Carry
