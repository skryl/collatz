import Collatz.Frontier
import Collatz.PairPositive

/-!
# A pause at tied charges

A tied pair has polynomial offset when a common center controls the
total mass. A short fair continuation absorbs that pair except with
probability at most one half. Contraction controls the new mass
separately, without conditioning the pair on any mass event.
-/

namespace Collatz.Block

open Finset

private theorem pause_spread (S : Family) (b : Bool) :
    spread (advance S b) ≤ spread S + 1 := by
  rw [← gap_cast, ← gap_cast]
  exact_mod_cast gap_advance_le S b

private theorem pause_reward {K R T : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    {N : ℕ} (F : Family → ℝ) (hF : ∀ U, 0 ≤ F U)
    (hgood : ∀ U, U.card < N → spread U ≤ T → minMass U ≤ R → K ≤ F U)
    (n : ℕ) (S : Family) (u v : Point) (hv : v ∈ S)
    (hsize : S.card < N) (hs : spread (insert u S) + n ≤ T) :
    K * R ≤ K * R * apartMean n v u + K * fair advance n minMass (insert u S)
      + R * fair advance n F (insert u S) := by
  induction n generalizing S u v with
  | zero =>
    simp only [fair_zero, apartMean_zero, Nat.cast_zero, add_zero] at hs ⊢
    have hm := mul_nonneg hK (minMass_nonneg (insert u S))
    have hf := mul_nonneg hR (hF (insert u S))
    by_cases he : v = u
    · subst u
      rw [apart, ite_eq_left rfl, mul_zero, zero_add]
      by_cases hmass : minMass (insert v S) ≤ R
      · have hk := hgood (insert v S) (by rwa [insert_eq_of_mem hv]) hs hmass
        linarith only [hm, mul_le_mul_of_nonneg_left hk hR]
      · linarith only [hf, mul_le_mul_of_nonneg_left (le_of_not_ge hmass) hK]
    · rw [apart, ite_eq_right he, mul_one]
      linarith only [hm, hf]
  | succ n ih =>
    have hadd (b : Bool) : advance (insert u S) b = insert (next u b) (advance S b) :=
      image_insert _ _ _
    have hrec (b : Bool) := ih (advance S b) (next u b) (next v b)
      (mem_advance.mpr ⟨v, hv, rfl⟩) (lt_of_le_of_lt (card_advance_le S b) hsize)
      (by
        rw [← hadd]
        rw [Nat.cast_succ] at hs
        linarith only [hs, pause_spread (insert u S) b])
    rw [fair_succ, fair_succ, apartMean_succ, hadd, hadd]
    linarith only [hrec false, hrec true]

private theorem pause_mass {P B : ℕ} (hP : 136 ≤ P)
    (hB : 64 * B ≤ P) (hpow : P ^ 12 ≤ 2 ^ B) (S : Family) (hcard : S.card ≤ P ^ 2)
    (z : ℝ) (hm : mass z S ≤ (P : ℝ) ^ 20 + 1) :
    fair advance P minMass S ≤ (P : ℝ) ^ 12 / 4 := by
  have hp : 136 ≤ (P : ℝ) := by exact_mod_cast hP
  have hone : (1 : ℝ) ≤ P := by linarith only [hp]
  have hs : size S ≤ (P : ℝ) ^ 2 := by unfold size; exact_mod_cast hcard
  have hh : mass z S ≤ 2 * (4 : ℝ) ^ B := by
    have h₁ : (P : ℝ) ^ 20 ≤ (4 : ℝ) ^ B := by
      calc
        _ ≤ (P : ℝ) ^ (12 * 2) := pow_le_pow_right₀ hone (by decide)
        _ ≤ (2 ^ B : ℝ) ^ 2 := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow) _
        _ = (4 : ℝ) ^ B := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linarith only [hm, h₁, one_le_pow₀ (n := B) (by norm_num : (1 : ℝ) ≤ 4)]
  have hdecay : (31 / 32 : ℝ) ^ P * 4 ^ B ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 31 / 32) (by norm_num) hB)
      (by positivity : (0 : ℝ) ≤ 4 ^ B))
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hsmall : (31 / 32 : ℝ) ^ P * mass z S ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ (31 / 32) ^ P)).trans
    linarith only [hdecay]
  have hlarge : 136 * (P : ℝ) ^ 2 ≤ (P : ℝ) ^ 12 := by
    apply le_trans _ (pow_le_pow_right₀ hone (by decide : 3 ≤ 12))
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (P : ℝ))]
  linarith only [fair_minMass_le P z S, hs, hsmall, hlarge, one_le_pow₀ (n := 2) hone]

private theorem pause_offset {P B : ℕ} (hP : 2 ≤ P) (hpow : P ^ 12 ≤ 2 ^ B)
    (S : Family) (z : ℝ) (hm : mass z S ≤ (P : ℝ) ^ 20 + 1)
    {u v : Point} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (htie : u.1 = v.1) :
    ((u.2 : ℤ) - v.2).natAbs ≤ 2 ^ (4 * B) := by
  have hdev : dev z u + dev z v ≤ mass z S := by
    rw [← sum_pair hne]
    apply sum_le_sum_of_subset_of_nonneg
    · exact insert_subset hu (singleton_subset_iff.mpr hv)
    · intro w _ _
      exact Real.sqrt_nonneg _
  have hgap := pair_moment_le_dev z u v htie.ge
  rw [Nat.sub_eq_zero_of_le htie.le, pow_zero, one_mul] at hgap
  have hp : 2 ≤ (P : ℝ) := by exact_mod_cast hP
  have hone : (1 : ℝ) ≤ P := by linarith only [hp]
  have hh : Pair.moment (0, (u.2 : ℤ) - v.2) ≤ (P : ℝ) ^ 24 := by
    apply le_trans _ (pow_le_pow_right₀ hone (by decide : 21 ≤ 24))
    linarith only [hgap, hdev, hm, one_le_pow₀ (n := 20) hone,
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (P : ℝ) ^ 20)]
  simp only [Pair.moment, Pair.z, pow_zero, div_one] at hh
  have hc := (Real.sqrt_le_iff.mp hh).2
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← pow_mul] at hc
  calc
    _ ≤ P ^ (24 * 2) := by exact_mod_cast hc
    _ = (P ^ 12) ^ 4 := by rw [← pow_mul]
    _ ≤ (2 ^ B) ^ 4 := Nat.pow_le_pow_left hpow _
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

/-- With probability at least a quarter a pause removes a point,
keeps the range within its deterministic allowance and restores the
mass bound. The reward formulation permits further conditional steps. -/
theorem fair_pause :
    ∃ P₀ : ℕ, ∀ P ≥ P₀, ∀ S : Family, S.card ≤ P^2 → minMass S ≤ (P : ℝ)^20 →
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u.1 = v.1) →
      ∀ K : ℝ, 0 ≤ K → ∀ F : Family → ℝ, (∀ U, 0 ≤ F U) →
      (∀ U, U.card < S.card → spread U ≤ spread S + (P : ℝ) →
        minMass U ≤ (P : ℝ)^12 → K ≤ F U) → K / 4 ≤ fair advance P F S := by
  obtain ⟨A, _, hsmall⟩ := Pair.smallOffsets 2 (by decide)
  obtain ⟨N, hbits⟩ := Pair.exists_offset_bits (64 + A * 4) (by positivity)
  refine ⟨N + 136, ?_⟩
  rintro P hP S hcard hm ⟨u, hu, v, hv, hne, htie⟩ K hK F hF hgood
  have hpos : 0 < P := by omega
  obtain ⟨B, hB, htime, hpow⟩ := hbits P (by omega)
  rw [add_mul, mul_assoc A] at htime
  obtain ⟨z, hz⟩ := minMass_approx S
  have hmz := hz.trans (add_le_add_left hm 1)
  have hmass := pause_mass (by omega : 136 ≤ P) (by omega : 64 * B ≤ P) hpow S hcard z hmz
  have hoff := pause_offset (by omega : 2 ≤ P) hpow S z hmz hu hv hne htie
  have hap : apartMean P v u ≤ 1 / 2 := by
    have he := Pair.meanUnmerged_eq_fair P v.1 0 v.2 u.2
    rw [Nat.add_zero, pow_zero, one_mul] at he
    rw [apartMean_eq_meanUnmerged, htie, he]
    apply (Pair.fair_alive_mono (by omega : A * (4 * B) ≤ P) _).trans
    have h := hsmall (4 * B) (by positivity) _ hoff
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hR : 0 < (P : ℝ) ^ 12 := by positivity
  have hpart := pause_reward hK hR.le F hF hgood P (S.erase u) u v
    (mem_erase.mpr ⟨hne.symm, hv⟩) (card_erase_lt_of_mem hu)
    (by rw [insert_erase hu])
  rw [insert_erase hu] at hpart
  apply (mul_le_mul_iff_right₀ hR).mp
  linarith only [hpart, mul_le_mul_of_nonneg_left hmass hK,
    mul_le_mul_of_nonneg_left hap (mul_nonneg hK hR.le)]

private theorem reset_reward {K R T : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    {N : ℕ} (F : Family → ℝ) (hF : ∀ U, 0 ≤ F U)
    (hgood : ∀ U, U.card < N → spread U ≤ T → minMass U ≤ R → K ≤ F U)
    (n : ℕ) (S : Family) (hsize : S.card < N) (hs : spread S + n ≤ T) :
    K * R ≤ K * fair advance n minMass S + R * fair advance n F S := by
  induction n generalizing S with
  | zero =>
    simp only [fair_zero, Nat.cast_zero, add_zero] at hs ⊢
    by_cases hm : minMass S ≤ R
    · have hk := hgood S hsize hs hm
      linarith only [mul_nonneg hK (minMass_nonneg S), mul_le_mul_of_nonneg_left hk hR]
    · exact (mul_le_mul_of_nonneg_left (le_of_not_ge hm) hK).trans
        (le_add_of_nonneg_right (mul_nonneg hR (hF S)))
  | succ n ih =>
    rw [Nat.cast_succ] at hs
    have hrec (b : Bool) := ih (advance S b) (lt_of_le_of_lt (card_advance_le S b) hsize)
      (by linarith only [hs, pause_spread S b])
    rw [fair_succ, fair_succ]
    linarith only [hrec false, hrec true]

/-- A pause also works if the interruption has already removed a point.
In that case the mass estimate alone suffices to restore the bounds. -/
theorem fair_reset :
    ∃ P₀ : ℕ, ∀ P ≥ P₀, ∀ S : Family, ∀ m : ℕ, S.card ≤ m → m ≤ P^2 →
      minMass S ≤ (P : ℝ)^20 → (S.card < m ∨ Tie S) →
      ∀ K : ℝ, 0 ≤ K → ∀ F : Family → ℝ, (∀ U, 0 ≤ F U) →
      (∀ U, U.card < m → spread U ≤ spread S + (P : ℝ) →
        minMass U ≤ (P : ℝ)^12 → K ≤ F U) → K / 4 ≤ fair advance P F S := by
  obtain ⟨N, hpause⟩ := fair_pause
  obtain ⟨N', hbits⟩ := Pair.exists_offset_bits 64 (by decide)
  refine ⟨N + N' + 136, ?_⟩
  intro P hP S m hs hm hmass hstop K hK F hF hgood
  rcases hstop with hdrop | htie
  · have hpos : 0 < P := by omega
    obtain ⟨B, _, htime, hpow⟩ := hbits P (by omega)
    obtain ⟨z, hz⟩ := minMass_approx S
    have hsmall := pause_mass (by omega : 136 ≤ P) (by omega : 64 * B ≤ P) hpow
      S (hs.trans hm) z (hz.trans (add_le_add_left hmass 1))
    have hR : 0 < (P : ℝ) ^ 12 := by positivity
    have hpart := reset_reward hK hR.le F hF hgood P S hdrop le_rfl
    apply (mul_le_mul_iff_right₀ hR).mp
    linarith only [hpart, mul_le_mul_of_nonneg_left hsmall hK, mul_nonneg hK hR.le]
  · exact hpause P (by omega) S (hs.trans hm) hmass htie K hK F hF
      (fun U hu => hgood U (lt_of_lt_of_le hu hs))

end Collatz.Block
