import Collatz.Mean

/-!
# Covering an octave by ratios of powers

Sort powers of three into small intervals after dividing by their
leading power of two. Two in the same interval give a small
multiplicative step. Its successive powers cover an octave in a
bounded number of steps, independently of the sample size.
-/

namespace Collatz.Mean

open Finset

private def rank (i : ℕ) := Nat.log 2 (3^i)

private def bin (K i : ℕ) := K * 3^i / 2^rank i

private theorem bin_lt (K i : ℕ) (hK : 0 < K) : bin K i < 2*K := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (rank i))).mpr
  have h : 3^i < 2^rank i * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact (Nat.mul_lt_mul_of_pos_left h hK).trans_eq (by ring)

private theorem same_bin (K : ℕ) (hK : 0 < K) : ∃ i j, i < j ∧ bin K i = bin K j := by
  have hf : Set.MapsTo (bin K) (↑(range (2*K+1))) (↑(range (2*K))) :=
    fun i _ => mem_range.mpr (bin_lt K i hK)
  obtain ⟨i, _, j, _, hij, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hf
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · exact ⟨i, j, h, he⟩
  · exact ⟨j, i, h, he.symm⟩

private theorem bin_ratio {K i j : ℕ} {ε : ℝ} (hε : 0 < ε) (hk : 1/ε < (K : ℝ))
    (he : bin K i = bin K j) :
    (3:ℝ)^i * 2^rank j ≤ (1+ε) * (3^j * 2^rank i) := by
  have hp : (0:ℝ) < K := lt_trans (by positivity) hk
  have h₀ : K ≤ bin K j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (rank j))).mpr
    (Nat.mul_le_mul_left K (Nat.pow_log_le_self _ (by positivity)))
  let p : ℝ := bin K j
  have h₁ : p+1 ≤ (1+ε)*p := by
    have h : 1 < ε * p := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp (hk.trans_le (Nat.cast_le.mpr h₀))
    linarith only [h]
  have h₂ : (K:ℝ)*3^i ≤ (p+1)*2^rank i := by
    have hx : K*3^i ≤ (bin K j + 1)*2^rank i := by
      rw [← he, mul_comm (bin K i + 1)]
      exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos (rank i))).le
    unfold p
    exact_mod_cast hx
  have h₃ : p*2^rank j ≤ (K:ℝ)*3^j := by
    unfold p bin
    exact_mod_cast Nat.div_mul_le_self (K*3^j) (2^rank j)
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = ((K:ℝ)*3^i)*2^rank j := by ring
    _ ≤ ((p+1)*2^rank i)*2^rank j :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ (((1+ε)*p)*2^rank i)*2^rank j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)
    _ = ((1+ε)*2^rank i) * (p*2^rank j) := by ring
    _ ≤ ((1+ε)*2^rank i) * ((K:ℝ)*3^j) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

private theorem ne_powers (a b : ℕ) (hb : 0 < b) : (2:ℝ)^a ≠ 3^b := by
  have hc : (3^b).Coprime (2^a) := ((show Nat.Coprime 3 2 by decide).pow_left b).pow_right a
  have h : (2:ℕ)^a ≠ 3^b := by
    intro he
    have heq := hc.eq_one_of_dvd (dvd_of_eq he.symm)
    have ht := Nat.pow_lt_pow_right (show 1 < 3 by decide) hb
    rw [pow_zero, heq] at ht
    exact lt_irrefl _ ht
  exact_mod_cast h

/-- Find distinct powers of two and three whose ratio, taken larger
over smaller, is at most the prescribed factor above one. -/
theorem small_ratio (ε : ℝ) (hε : 0 < ε) : ∃ a b : ℕ,
    ((2:ℝ)^a < (3:ℝ)^b ∧ (3:ℝ)^b ≤ (1+ε)*2^a) ∨
    ((3:ℝ)^b < (2:ℝ)^a ∧ (2:ℝ)^a ≤ (1+ε)*3^b) := by
  obtain ⟨K, hk⟩ := exists_nat_gt (1/ε)
  have hK : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  obtain ⟨i, j, hij, he⟩ := same_bin K hK
  have hr : rank i ≤ rank j :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hij.le)
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hij.le
  have hpos : (0:ℝ) < 3^i * 2^rank i := by positivity
  refine ⟨a, b, ?_⟩
  rcases lt_or_gt_of_ne (ne_powers a b (by omega)) with h|h
  · refine Or.inl ⟨h, (mul_le_mul_iff_right₀ hpos).mp ?_⟩
    have h' := bin_ratio hε hk he.symm
    rw [ha, hb, pow_add, pow_add] at h'
    convert h' using 1 <;> ring
  · refine Or.inr ⟨h, (mul_le_mul_iff_right₀ hpos).mp ?_⟩
    have h' := bin_ratio hε hk he
    rw [ha, hb, pow_add, pow_add] at h'
    convert h' using 1 <;> ring

private theorem power_growth (u v i : ℕ) (huv : u < v) :
    (u+i)*u^i ≤ v^i*u := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (u+(i+1))*u ≤ v*(u+i) := by
      apply le_trans _ (Nat.mul_le_mul_right (u+i) (show u+1 ≤ v from huv))
      rw [show (u+1)*(u+i) = (u+(i+1))*u+i by ring]
      exact Nat.le_add_right _ _
    calc
      _ = ((u+(i+1))*u)*u^i := by rw [pow_succ', mul_assoc]
      _ ≤ (v*(u+i))*u^i := Nat.mul_le_mul_right _ h
      _ = v*((u+i)*u^i) := mul_assoc _ _ _
      _ ≤ v*(v^i*u) := Nat.mul_le_mul_left v ih
      _ = _ := by rw [pow_succ', mul_assoc]

/-- After at most u steps, multiplication by v/u crosses any ratio
in [1,2]. Take the first crossing to control the overshoot. -/
theorem octave_grid (u v : ℕ) (hu : 0 < u) (huv : u < v) :
    ∃ k : ℕ, ∀ n ≥ 1, ∀ m ≥ n, m ≤ 2*n →
      ∃ i ≤ k, u^i*m ≤ v^i*n ∧ u*(v^i*n) ≤ v*(u^i*m) := by
  refine ⟨u, ?_⟩
  intro n hn m hm hmn
  have h₂ : u^u*2 ≤ v^u := by
    apply Nat.le_of_mul_le_mul_right _ hu
    exact (show u^u*2*u = (u+u)*u^u by ring).trans_le (power_growth u v u huv)
  have h₃ : u^u*m ≤ v^u*n := by
    calc
      _ ≤ u^u*(2*n) := Nat.mul_le_mul_left _ hmn
      _ = (u^u*2)*n := (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ h₂
  have hex : ∃ i, u^i*m ≤ v^i*n := ⟨u, h₃⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h₃, Nat.find_spec hex, ?_⟩
  cases hi : Nat.find hex with
  | zero => simpa using Nat.mul_le_mul huv.le hm
  | succ i =>
    have h : v^i*n ≤ u^i*m :=
      (Nat.lt_of_not_ge (Nat.find_min hex (show i < Nat.find hex by omega))).le
    calc
      _ = (u*v)*(v^i*n) := by rw [pow_succ']; ac_rfl
      _ ≤ (u*v)*(u^i*m) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_succ']; ac_rfl

end Collatz.Mean
