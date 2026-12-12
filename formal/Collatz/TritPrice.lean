import Collatz.TritEnergy

/-!
# Removing the two weights from a translated fourth moment
-/

namespace Collatz.Trit


/-- Rational tilt for the ordinary slope constraint. -/
noncomputable def base : ℝ := 1402309577/1000000000
noncomputable def z : ℝ := (1+odds)/base

theorem z_pos : 0 < z := by unfold z base odds; norm_num
theorem z_le : z ≤ 19318132/10000000 := by unfold z base odds; norm_num

private theorem price {k t D : ℕ} (h : 2^k ≤ 3^t * 2^D) :
    base^k ≤ (1403/1000:ℝ)^D * odds^t := by
  have hr : (2:ℝ)^k ≤ 3^t * 2^D := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : 41 ≠ (0:ℕ))
    (mul_nonneg (by positivity) (pow_nonneg odds_pos.le _))
  calc
    _ = (base^41)^k := by rw [pow_right_comm]
    _ ≤ ((2:ℝ)^20)^k := pow_le_pow_left₀ (by unfold base; positivity) (by unfold base; norm_num) _
    _ = ((2:ℝ)^k)^20 := by rw [pow_right_comm]
    _ ≤ (3^t * (2:ℝ)^D)^20 := pow_le_pow_left₀ (by positivity) hr _
    _ = ((2:ℝ)^20)^D * ((3:ℝ)^20)^t := by
      rw [mul_pow, pow_right_comm, pow_right_comm (2:ℝ), mul_comm]
    _ ≤ ((1403/1000:ℝ)^41)^D * (odds^41)^t :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _)
        (pow_le_pow_left₀ (by positivity) (by unfold odds; norm_num) _)
        (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_right_comm (1403/1000:ℝ), pow_right_comm odds]

private theorem remove {k t e P D : ℕ} {C M : ℝ}
    (ht : 2^k ≤ 3^t * 2^D) (he : 2^(k+P) ≤ 3^(t+e) * 2^D)
    (hw : (C*odds^(t+e))^4 ≤ M * (1+odds)^(4*k+2*P) * (odds^e)^2) :
    C^4 ≤ ((1403/1000:ℝ)^D)^4 * M * z^(4*k+2*P) := by
  have ha := odds_pos
  have hb : 0 < base := by unfold base; norm_num
  have hp : base^(4*k+2*P) = (base^k)^2 * (base^(k+P))^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  let R := (1403/1000:ℝ)^D
  rw [z, div_pow (1+odds), ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (odds^e)^2 by positivity)
  calc
    _ = C^4 * ((base^k)^2 * (base^(k+P))^2) * (odds^e)^2 := by rw [hp]
    _ ≤ C^4 * ((R * odds^t)^2 * (R * odds^(t+e))^2) * (odds^e)^2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (price ht) _)
        (pow_le_pow_left₀ (by positivity) (price he) _) (by positivity) (by positivity)
    _ = R^4 * (C * odds^(t+e))^4 := by rw [pow_add]; ring
    _ ≤ R^4 * (M * (1+odds)^(4*k+2*P) * (odds^e)^2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by simp only [mul_assoc]; rfl

/-- The additional allowance costs three quarters of a bit per unit. -/
def charge (G : ℕ) := G - G/4

/-- Price for any fixed part of the slack. -/
def Affordable (W m : ℕ) (c : ℝ) : Prop :=
  ((1403/1000:ℝ)^4 * 2)^W ≤ c^m

theorem regular_price (m : ℕ) : Affordable (11*m/5) m 91 := by
  unfold Affordable
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ (0:ℕ)) (by positivity)
  rw [← pow_mul, pow_right_comm (91:ℝ)]
  calc
    _ ≤ ((1403/1000:ℝ)^4*2)^(11*m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem coarse_price (m : ℕ) : Affordable (11*m/5) m 98 :=
  (regular_price m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

private theorem deficit {W m : ℕ} {c : ℝ} (h : Affordable W m c) (G : ℕ) :
    (((1403/1000:ℝ)^(W+G))^4 * 2^(W+G)) ≤ c^m * (2^(charge G))^4 := by
  rw [pow_right_comm, ← mul_pow, pow_add]
  apply mul_le_mul h _ (by positivity) (le_trans (by positivity) h)
  rw [← pow_mul (2:ℝ)]
  apply (pow_le_pow_left₀ (by positivity)
    (by norm_num : (1403/1000:ℝ)^4 * 2 ≤ 2^3) G).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold charge; omega)

theorem unweight_for {W : ℕ} {c : ℝ} {k t e m G u f : ℕ} {C B : ℝ}
    (hW : Affordable W m c) (ht : 2^k ≤ 3^t * 2^(W+G))
    (he : 2^(k+1000*m) ≤ 3^(t+e) * 2^(W+G))
    (hw : (C*odds^(t+e))^4 ≤ B^2 * 2^(W+G) * (1001/1000:ℝ)^u *
      (101865/100000:ℝ)^f * (1+odds)^(4*k+2*(1000*m)) * (odds^e)^2 / 2^(2*(1000*m))) :
    C^4 ≤ B^2 * (2^(charge G))^4 * (z^k)^4 *
      (c^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^f * (z/2)^(2*(1000*m))) := by
  have hz := z_pos
  have h := remove (M := B^2 * 2^(W+G) * (1001/1000:ℝ)^u *
      (101865/100000:ℝ)^f / 2^(2*(1000*m))) ht he (C := C) (by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; exact hw)
  apply h.trans
  rw [pow_add z, Nat.mul_comm 4 k, pow_mul z k]
  let Q := B^2 * (1001/1000:ℝ)^u * (101865/100000:ℝ)^f * (z^k)^4 * (z/2)^(2*(1000*m))
  calc
    _ = (((1403/1000:ℝ)^(W+G))^4 * 2^(W+G)) * Q := by
      unfold Q
      rw [div_pow z]
      ring
    _ ≤ (c^m * (2^(charge G))^4) * Q := mul_le_mul_of_nonneg_right (deficit hW _) (by unfold Q; positivity)
    _ = _ := by unfold Q; ring

theorem unweight {k t e m G u f : ℕ} {C B : ℝ}
    (ht : 2^k ≤ 3^t * 2^(11*m/5+G))
    (he : 2^(k+1000*m) ≤ 3^(t+e) * 2^(11*m/5+G))
    (hw : (C*odds^(t+e))^4 ≤ B^2 * 2^(11*m/5+G) * (1001/1000:ℝ)^u *
      (101865/100000:ℝ)^f * (1+odds)^(4*k+2*(1000*m)) * (odds^e)^2 / 2^(2*(1000*m))) :
    C^4 ≤ B^2 * (2^(charge G))^4 * (z^k)^4 *
      (98^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^f * (z/2)^(2*(1000*m))) :=
  unweight_for (coarse_price m) ht he hw

theorem cost_for {W : ℕ} {c : ℝ} {k t e m G u f : ℕ} {C R r : ℝ} (hW : Affordable W m c) (hk : 1000*m ≤ k)
    (hc : 0 ≤ C) (hr : 0 < r) (hR : z*r ≤ 2*R)
    (ht : 2^k ≤ 3^t * 2^(W+G))
    (he : 2^(k+1000*m) ≤ 3^(t+e) * 2^(W+G))
    (hw : (C*odds^(t+e))^4 ≤
      (40000*(1000*m:ℕ)*(10:ℝ)^25)^2 * 2^(W+G) * (1001/1000:ℝ)^u *
      (101865/100000:ℝ)^f * (1+odds)^(4*k+2*(1000*m)) * (odds^e)^2 / 2^(2*(1000*m)))
    (h : c^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^f * (z/2)^(2*(1000*m)) ≤ (r^k)^4) :
    C ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^(charge G) * R^k) := by
  have hz := z_pos
  have hR' : 0 < R := by nlinarith only [hR, mul_pos hz hr]
  let D : ℝ := 10^30*((k:ℝ)+1)
  have hd : 1 ≤ D := by unfold D; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have he' : (40000*(1000*m:ℕ)*(10:ℝ)^25)^2 ≤ D^4 := by
    have hb : (40000*(1000*m:ℕ)*(10:ℝ)^25) ≤ D := by
      have hs : ((1000*m:ℕ):ℝ) ≤ k := by exact_mod_cast hk
      unfold D
      linarith only [hs,Nat.cast_nonneg (α := ℝ) k]
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans (pow_le_pow_right₀ hd (by decide))
  apply (pow_le_pow_iff_left₀ hc (by positivity) (by decide : 4 ≠ (0:ℕ))).mp
  have hp : 0 ≤ c^m := le_trans (by positivity) hW
  apply (unweight_for hW ht he hw).trans
  calc
    _ ≤ D^4 * (2^(charge G))^4 * (z^k)^4 * (r^k)^4 := by gcongr
    _ = (D * 2^(charge G) * (z*r)^k)^4 := by simp only [mul_pow, mul_assoc]
    _ ≤ (D * 2^(charge G) * (2*R)^k)^4 := by have := hd; gcongr
    _ = _ := by rw [mul_pow (2:ℝ) R]; unfold D; ring

theorem cost {k t e m G u f : ℕ} {C R r : ℝ} (hk : 1000*m ≤ k)
    (hc : 0 ≤ C) (hr : 0 < r) (hR : z*r ≤ 2*R)
    (ht : 2^k ≤ 3^t * 2^(11*m/5+G))
    (he : 2^(k+1000*m) ≤ 3^(t+e) * 2^(11*m/5+G))
    (hw : (C*odds^(t+e))^4 ≤
      (40000*(1000*m:ℕ)*(10:ℝ)^25)^2 * 2^(11*m/5+G) * (1001/1000:ℝ)^u *
      (101865/100000:ℝ)^f * (1+odds)^(4*k+2*(1000*m)) * (odds^e)^2 / 2^(2*(1000*m)))
    (h : 98^m * (1001/1000:ℝ)^u * (101865/100000:ℝ)^f * (z/2)^(2*(1000*m)) ≤ (r^k)^4) :
    C ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^(charge G) * R^k) :=
  cost_for (coarse_price m) hk hc hr hR ht he hw h

end Collatz.Trit
