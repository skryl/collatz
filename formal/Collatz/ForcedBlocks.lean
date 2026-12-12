import Collatz.CarryUniform
import Collatz.BarrierResidue

/-!
# Padding inverse words to a fixed time
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

theorem doubles (s x : ℕ) :
    shortcut^[s] (2^s*x) = x ∧ oddInputs s (2^s*x) = 0 := by
  induction s with
  | zero => simp [oddInputs]
  | succ s ih =>
    rw [pow_succ', mul_assoc, iterate_succ_apply, oddInputs]
    simpa only [show shortcut (2*(2^s*x)) = 2^s*x by simp [shortcut],
      Nat.mul_mod_right, Nat.add_zero] using ih

theorem one_odd {x y e : ℕ} (he : 0 < e) (h : 2^e*x = 3*y+1) :
    shortcut^[e] y = x ∧ oddInputs e y = 1 := by
  cases e with
  | zero => omega
  | succ e =>
    rw [pow_succ', mul_assoc] at h
    have ho : y%2 = 1 := by omega
    have hs : shortcut y = 2^e*x := by
      rw [shortcut, ite_eq_right (by omega), ← h]
      simp
    rw [iterate_succ_apply, oddInputs, hs, ho, (doubles e x).1, (doubles e x).2]
    exact ⟨rfl,rfl⟩

theorem unit_double {y : ℕ} (s : ℕ) (hy : y%3 ≠ 0) : (2^s*y)%3 ≠ 0 := by
  intro he
  have hp : Nat.Prime 3 := by decide
  rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero he) with hd|hd
  · exact (by decide : ¬ 3 ∣ (2:ℕ)) (hp.dvd_of_dvd_pow hd)
  · exact hy (Nat.mod_eq_zero_of_dvd hd)

/-- Unused time in an inverse word is filled by inverse doublings.
These keep the new starting value coprime to three. -/
theorem padded {r s y : ℕ} (h : Within r s y) :
    ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[s] x = y ∧ oddInputs s x = r := by
  induction r generalizing s y with
  | zero =>
    exact ⟨2^s*y, unit_double s h, doubles s y⟩

  | succ r ih =>
    obtain ⟨e,z,he,hs,hz,ht⟩ := h
    obtain ⟨x,hx,h₁,h₂⟩ := ih ht
    refine ⟨x,hx,?_,?_⟩
    · rw [← Nat.add_sub_of_le hs, iterate_add_apply, h₁]
      exact (one_odd he hz).1
    · rw [← Nat.sub_add_cancel hs, oddInputs_add_steps, h₁, h₂]
      exact congrArg (r+·) (one_odd he hz).2

noncomputable def scale (r s : ℕ) : ℝ := 2^s / 3^r

theorem scale_pos (r s : ℕ) : 0 < scale r s := by unfold scale; positivity

/-- A single bounded error allowance works for each lift at this scale. -/
theorem block {r s : ℕ} (h : Covers r s) (hd : 1 < scale r s) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, y%3 ≠ 0 →
      ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[s] x = y ∧ oddInputs s x = r ∧
        scale r s * (y-C) + C ≤ x ∧ x ≤ scale r s * y := by
  let H := 1 + (range (2^s)).sup (Barrier.offset s)
  let C : ℝ := H / ((2:ℝ)^s-3^r)
  have hD : 0 < (2:ℝ)^s-3^r := by
    unfold scale at hd
    exact sub_pos.mpr ((one_lt_div (by positivity)).mp hd)
  have hH : 0 < H := by unfold H; omega
  have hc : 0 < C := div_pos (by exact_mod_cast hH) hD
  have hC : C*((2:ℝ)^s-3^r) = H := div_mul_cancel₀ _ hD.ne'
  refine ⟨C,hc,fun y hy => ?_⟩
  obtain ⟨x,hx,he,ho⟩ := padded (h y hy)
  have h₀ : Barrier.offset s x ≤ H := by
    rw [← Barrier.offset_mod s x]
    apply le_trans (le_sup (f := Barrier.offset s)
      (mem_range.mpr (Nat.mod_lt x (by positivity : 0 < 2^s))))
    unfold H
    omega
  have h₁ := Barrier.offset_eq s x
  rw [he,ho] at h₁
  have h₂ : (3:ℝ)^r*x + Barrier.offset s x = 2^s*y := by exact_mod_cast h₁
  have h₃ : (Barrier.offset s x:ℝ) ≤ H := by exact_mod_cast h₀
  refine ⟨x,hx,he,ho,?_,?_⟩
  · unfold scale
    field_simp
    linarith only [h₂,h₃,hC]
  · unfold scale
    field_simp
    linarith only [h₂,Nat.cast_nonneg (α := ℝ) (Barrier.offset s x)]

/-- Compose the same inverse length repeatedly. The additive allowance C
is unchanged, irrespective of how many blocks are used. -/
theorem repeat_block {r s : ℕ} (h : Covers r s) (hd : 1 < scale r s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k y : ℕ, y%3 ≠ 0 →
      ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[s*k] x = y ∧ oddInputs (s*k) x = r*k ∧
        scale r s ^ k * (y-C) + C ≤ x ∧ x ≤ scale r s ^ k * y := by
  obtain ⟨C,hC,hb⟩ := block h hd
  refine ⟨C,hC,?_⟩
  intro k
  induction k with
  | zero =>
    intro y hy
    refine ⟨y,hy,?_⟩
    simp [oddInputs]
  | succ k ih =>
    intro y hy
    obtain ⟨z,hz,ht,ho,hl,hu⟩ := ih y hy
    obtain ⟨x,hx,ht',ho',hl',hu'⟩ := hb z hz
    have hv := (scale_pos r s).le
    refine ⟨x,hx,?_,?_,?_,?_⟩
    · rw [Nat.mul_succ,iterate_add_apply,ht',ht]
    · rw [Nat.mul_succ, Nat.add_comm (s*k), oddInputs_add_steps, ht', ho', ho,
        Nat.add_comm r, Nat.mul_succ]
    · rw [pow_succ', mul_assoc]
      apply le_trans _ hl'
      exact add_le_add_left (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hl) hv) _
    · rw [pow_succ',mul_assoc]
      exact hu'.trans (mul_le_mul_of_nonneg_left hu hv)

/-- Every unit in the target interval has a preimage at the specified two
costs, and the preimage is itself a unit. All intervals are half open. -/
def Contains (n D t j z H : ℕ) : Prop :=
  ∀ y : ℕ, z ≤ y → y < z+H → y%3 ≠ 0 →
    ∃ x : ℕ, n ≤ x ∧ x < n+D ∧ x%3 ≠ 0 ∧ shortcut^[t] x = y ∧ oddInputs t x = j

theorem patch {r s : ℕ} (h : Covers r s) (hd : 1 < scale r s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k H D : ℕ, (C+H)*scale r s^k ≤ D →
      ∀ n : ℕ, ∃ z : ℕ, 5 ≤ z ∧ Contains n D (s*k) (r*k) z H := by
  obtain ⟨C,hC,hb⟩ := repeat_block h hd
  refine ⟨C+5,by linarith,?_⟩
  intro k H D hD n
  let a := scale r s ^ k
  have ha : 0 < a := pow_pos (scale_pos r s) _
  let z := ⌊(n:ℝ)/a+C⌋₊+5
  refine ⟨z, by unfold z; omega, ?_⟩
  intro y hy hy' hunit
  obtain ⟨x,hx,ht,ho,hl,hu⟩ := hb k y hunit
  change a*((y:ℝ)-C)+C ≤ x at hl
  change (x:ℝ) ≤ a*y at hu
  change (C+5+(H:ℝ))*a ≤ D at hD
  have hf := Nat.floor_le (show 0 ≤ (n:ℝ)/a+C by positivity)
  have hf' := Nat.lt_floor_add_one ((n:ℝ)/a+C)
  have hy₁ : (z:ℝ) ≤ y := by exact_mod_cast hy
  have hy₂ : (y:ℝ) < z+(H:ℝ) := by exact_mod_cast hy'
  unfold z at hy₁ hy₂
  push_cast at hy₁ hy₂
  refine ⟨x,?_,?_,hx,ht,ho⟩
  · have hh : (n:ℝ)/a ≤ y-C := by linarith
    have hn : (n:ℝ) ≤ x := by linarith only [hl,hC,(div_le_iff₀ ha).mp hh]
    exact_mod_cast hn
  · have hh : (y:ℝ)-(C+5+H) < n/a := by linarith
    have hn : (x:ℝ) < n+(D:ℝ) := by linarith only [hu,hD,(lt_div_iff₀ ha).mp hh]
    exact_mod_cast hn

end Collatz.Carry.Forced
