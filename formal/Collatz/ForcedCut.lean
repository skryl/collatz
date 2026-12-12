import Collatz.ForcedScale

/-!
# An upper bound on the numerator rules out late odd inputs
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

private theorem step_count (s x : ℕ) :
    oddInputs (s+1) x = oddInputs s x + shortcut^[s] x % 2 := by
  rw [oddInputs_add_steps]
  simp [oddInputs]

private theorem skip_even {j s y : ℕ} (h : Within j s (2*y)) :
    Within j (s+1) y := by
  cases j with
  | zero =>
    have hx : (2*y)%3 ≠ 0 := h
    change y%3 ≠ 0
    omega
  | succ j =>
    obtain ⟨e,z,he,hs,hz,ht⟩ := h
    exact ⟨e+1,z,by omega,by omega,by rw [pow_succ, mul_assoc,hz],by simpa using ht⟩

/-- An actual orbit from a unit witnesses a legal inverse word. -/
theorem from_orbit {x : ℕ} (hx : x%3 ≠ 0) (s : ℕ) :
    Within (oddInputs s x) s (shortcut^[s] x) := by
  induction s with
  | zero => exact hx
  | succ s ih =>
    rw [step_count,iterate_succ_apply']
    let y := shortcut^[s] x
    change Within _ _ y at ih
    change Within (oddInputs s x + y%2) _ (shortcut y)
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · rw [h,Nat.add_zero,shortcut,ite_eq_left h]
      exact skip_even (by rwa [show 2*(y/2)=y by omega])
    · rw [h,shortcut,ite_eq_right (by omega)]
      exact ⟨1,y,by decide,by omega,by norm_num; omega,by simpa using ih⟩

theorem within_iff {j s y : ℕ} : Within j s y ↔
    ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[s] x = y ∧ oddInputs s x = j := by
  refine ⟨padded,?_⟩
  rintro ⟨x,hx,rfl,rfl⟩
  exact from_orbit hx s

private theorem even_of_small {s x : ℕ}
    (h : Barrier.offset (s+1) x < 2^s) :
    shortcut^[s] x % 2 = 0 := by
  have h₁ := Barrier.offset_eq s x
  have h₂ := Barrier.offset_eq (s+1) x
  by_contra! hh
  have ho : shortcut^[s] x%2=1 := by omega
  have hs : 2*shortcut (shortcut^[s] x) = 3*shortcut^[s] x+1 := by
    rw [shortcut,ite_eq_right hh]
    omega
  rw [step_count,ho,pow_succ,pow_succ,iterate_succ_apply',mul_assoc (2^s),hs] at h₂
  have hn : Barrier.offset (s+1) x = 3*Barrier.offset s x + 2^s := by
    linear_combination h₂ - 3*h₁
  omega

theorem cut {s m x : ℕ} (h : Barrier.offset (m+s) x < 2^m) :
    shortcut^[m] x = 2^s*shortcut^[m+s] x ∧ oddInputs (m+s) x = oddInputs m x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc] at h ⊢
    have ho := even_of_small (h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m s)))
    have hs : 2*shortcut^[m+s+1] x = shortcut^[m+s] x := by
      rw [iterate_succ_apply',shortcut,ite_eq_left ho]
      omega
    have hj : oddInputs (m+s+1) x = oddInputs (m+s) x := by
      rw [step_count,ho,Nat.add_zero]
    have ht : Barrier.offset (m+s+1) x = Barrier.offset (m+s) x := by
      rw [Barrier.offset,Barrier.offset,hj,pow_succ,mul_assoc,hs]
    obtain ⟨he,hc⟩ := ih (ht ▸ h)
    rw [pow_succ,mul_assoc,hs,hj,he,hc]
    exact ⟨rfl,rfl⟩

/-- Approximating each inverse at time t. The radius in starting
coordinates is 2^m / 3^j, independent of t. -/
def Near (j t m y : ℕ) : Prop :=
  ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[t] x = y ∧ oddInputs t x = j ∧
    Barrier.offset t x < 2^m

private theorem move_back {j t m y : ℕ} (h : Near j t m y) :
    Within j (min t m) (2^(t-min t m)*y) := by
  obtain ⟨x,hx,rfl,rfl,ha⟩ := h
  rcases le_total t m with ht|ht
  · rw [min_eq_left ht,Nat.sub_self,pow_zero,one_mul]
    exact from_orbit hx t
  · rw [min_eq_right ht]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_sub_cancel_left]
    obtain ⟨h₁,h₂⟩ := cut ha
    rw [← h₁,h₂]
    exact from_orbit hx m

theorem large_unit {z : ℕ} (hz : z%3 ≠ 0) (j s Y : ℕ) :
    ∃ y : ℕ, Y ≤ y ∧ y%3 ≠ 0 ∧ 2^s*y ≡ z [MOD 3^(j+1)] := by
  let q := 3^(j+1)
  let d := (q+1)/2
  have hp : q%2=1 := by rw [show q=3^(j+1) by rfl,Nat.pow_mod]; simp
  have hi : 2*d ≡ 1 [MOD q] := by
    rw [show 2*d = 1+q by unfold d; omega]
    simp [Nat.ModEq]
  let y := d^s*z + q*Y
  have he : 2^s*y ≡ z [MOD q] := by
    have hm : y ≡ d^s*z [MOD q] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    refine (hm.mul_left _).trans ?_
    rw [← mul_assoc, ← mul_pow]
    simpa using (hi.pow s).mul_right z
  refine ⟨y,?_,?_,he⟩
  · exact (Nat.le_mul_of_pos_left Y (show 0 < q by unfold q; positivity)).trans
      (Nat.le_add_left _ _)
  · intro hh
    have hq : 3 ∣ q := dvd_pow_self _ (by omega)
    have hr : 2^s*y%3 = z%3 := he.of_dvd hq
    apply hz
    rw [← hr,Nat.mul_mod,hh,mul_zero, Nat.zero_mod]

/-- Even allowing a different inverse for every sufficiently large unit
forces both time and the logarithmic allowance up to the worst cost. -/
theorem necessary {j t m : ℕ} (h : ∀ᶠ y : ℕ in atTop, y%3 ≠ 0 → Near j t m y) :
    worst j ≤ min t m := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 h
  apply worst_le
  intro z hz
  obtain ⟨y,hy,hu,he⟩ := large_unit hz j (t-min t m) Y
  exact table_transfer he.symm (move_back (hY y hy hu))

end Collatz.Carry.Forced
