import Collatz.ForcedCut

/-!
# A uniform numerator bound independent of the time spent after the last odd step
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

private theorem repeated_cost {r s : ℕ} (h : Covers r s) (hd : 1 < scale r s) :
    ∃ N : ℕ, ∀ k y : ℕ, y%3 ≠ 0 →
      ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[s*k] x = y ∧ oddInputs (s*k) x = r*k ∧
        Barrier.offset (s*k) x ≤ 2^(s*k)*N := by
  obtain ⟨C,hC,hb⟩ := repeat_block h hd
  refine ⟨⌈C⌉₊,fun k y hy => ?_⟩
  obtain ⟨x,hx,ht,ho,hl,_⟩ := hb k y hy
  refine ⟨x,hx,ht,ho,?_⟩
  have he := Barrier.offset_eq (s*k) x
  rw [ho,ht] at he
  have he' : (3:ℝ)^(r*k)*x + Barrier.offset (s*k) x = 2^(s*k)*y := by exact_mod_cast he
  rw [scale,div_pow,← pow_mul,← pow_mul] at hl
  have hb' : (2:ℝ)^(s*k)*(y-C) ≤ x*3^(r*k) := by
    rw [← div_le_iff₀ (show (0:ℝ) < 3^(r*k) by positivity),mul_div_right_comm]
    exact (le_add_of_nonneg_right hC.le).trans hl
  have h' : (Barrier.offset (s*k) x:ℝ) ≤ 2^(s*k)*C := by linarith only [he',hb']
  exact_mod_cast h'.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil C) (by positivity))

private theorem extra_cost (r : ℕ) :
    ∃ H : ℕ, ∀ a : ℕ, a < r → ∀ t : ℕ, 4*r ≤ t → ∀ y : ℕ, y%3 ≠ 0 →
      ∃ z : ℕ, z%3 ≠ 0 ∧ shortcut^[t] z = y ∧ oddInputs t z = a ∧
        Barrier.offset t z ≤ H := by
  let v := 4*r
  refine ⟨(range (2^v)).sup (Barrier.offset v),fun a ha t ht y hy => ?_⟩
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ t from ht)
  have hu := unit_double p hy

  have hw : Within a v (2^p*y) := by
    obtain ⟨b,e,hb,hc,hd,he⟩ := (tablePath_iff _ _ _).mpr (covers_worst a _ hu)
    exact (tablePath_iff _ _ _).mp ⟨b,e,hb,hc,hd,he.trans
      ((worst_le_four a).trans (Nat.mul_le_mul_left _ ha.le))⟩
  obtain ⟨z,hz,hs,hj⟩ := padded hw
  have ht : shortcut^[v+p] z = y := by
    rw [Nat.add_comm,iterate_add_apply,hs,(doubles p y).1]
  have ho : oddInputs (v+p) z = a := by
    rw [oddInputs_add_steps,hs,(doubles p y).2,Nat.add_zero,hj]
  refine ⟨z,hz,ht,ho,?_⟩
  have he : Barrier.offset (v+p) z = Barrier.offset v z := by
    rw [Barrier.offset,Barrier.offset,ht,ho,hs,hj,pow_add,mul_assoc]
  rw [he,← Barrier.offset_mod v z]
  exact le_sup (f := Barrier.offset v) (mem_range.mpr (Nat.mod_lt z (by positivity)))

private theorem offset_add (u v x : ℕ) :
    Barrier.offset (u+v) x =
    3^oddInputs v (shortcut^[u] x) * Barrier.offset u x +
    2^u * Barrier.offset v (shortcut^[u] x) := by
  have he := Barrier.offset_eq (u+v) x
  have ht : shortcut^[u+v] x = shortcut^[v] (shortcut^[u] x) := by
    rw [add_comm,iterate_add_apply]
  rw [oddInputs_add_steps,pow_add,pow_add,ht] at he
  linear_combination he - 3^oddInputs v (shortcut^[u] x) * Barrier.offset_eq u x -
    2^u * Barrier.offset_eq v (shortcut^[u] x)

/-- From a single finite table we get the entire upper half-plane,
up to a fixed additive allowance in the logarithm of the numerator. -/
theorem table_bound {r s : ℕ} (hr : 0 < r) (h : Covers r s) (hd : 1 < scale r s) :
    ∃ K : ℕ, ∀ j t m : ℕ, s*(j/r)+K ≤ min t m →
      ∀ y : ℕ, y%3 ≠ 0 → Near j t m y := by
  obtain ⟨N,hN⟩ := repeated_cost h hd
  obtain ⟨H,hH⟩ := extra_cost r
  let K := 4*r + (3^r*N+H)
  refine ⟨K,fun j t m htm y hy => ?_⟩
  let k := j/r
  let a := j%r
  have ha : a < r := Nat.mod_lt j hr
  have ht : s*k + K ≤ t := (le_min_iff.mp htm).1
  have hm : s*k + K ≤ m := (le_min_iff.mp htm).2
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show s*k ≤ t by omega)
  obtain ⟨z,hz,hz₁,hz₂,hz₃⟩ := hH a ha v (by unfold K at ht; omega) y hy
  obtain ⟨x,hx,hx₁,hx₂,hx₃⟩ := hN k z hz
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [Nat.add_comm,iterate_add_apply,hx₁,hz₁]
  · rw [oddInputs_add_steps,hx₁,hz₂,hx₂]
    exact Nat.div_add_mod j r
  · rw [offset_add,hx₁,hz₂]
    have hk : 3^r*N+H < 2^K := by
      exact (show 3^r*N+H ≤ K by unfold K; omega).trans_lt Nat.lt_two_pow_self
    calc
      _ ≤ 3^r*(2^(s*k)*N)+2^(s*k)*H :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha.le) hx₃)
          (Nat.mul_le_mul_left _ hz₃)
      _ = 2^(s*k)*(3^r*N+H) := by ring
      _ < 2^(s*k)*2^K := Nat.mul_lt_mul_of_pos_left hk (by positivity)
      _ ≤ 2^m := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hm

private theorem budget {r s : ℕ} (hr : 0 < r) {c : ℝ} (h : (s:ℝ)/r < c)
    (K : ℕ) : ∀ᶠ j : ℕ in atTop, s*(j/r)+K ≤ ⌊c*j⌋₊ := by
  have hv := sub_pos.mpr h
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (K/(c-(s:ℝ)/r)))] with j hj
  have hj' := (div_le_iff₀ hv).mp hj
  have hf : (s:ℝ)*(↑(j/r):ℝ) ≤ (s:ℝ)/r*j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < r),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast Nat.div_mul_le_self j r
  apply Nat.le_floor
  push_cast
  linarith only [hj',hf]

/-- The exponent on the numerator can be arbitrarily close to the
worst-cost limit. The estimate holds simultaneously for all later times. -/
theorem sufficient {κ c : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hc : κ < c) :
    ∀ᶠ j : ℕ in atTop, ∀ t m : ℕ, ⌊c*j⌋₊ ≤ min t m →
      ∀ y : ℕ, y%3 ≠ 0 → Near j t m y := by
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((worst_limit hκ he).eventually (gt_mem_nhds hc))).exists
  have h₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hd : 1 < scale r (worst r) := by
    apply (Real.log_pos_iff (scale_pos _ _).le).mp
    rw [scale, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hf := growth_pos hκ he (worst_strict hr hκ he).le
    rw [div_mul_eq_mul_div, sub_pos, lt_div_iff₀ h₀] at hf
    linarith only [hf]
  obtain ⟨K,hK⟩ := table_bound hr (covers_worst r) hd
  filter_upwards [budget hr h K] with j hj t m ht
  exact hK j t m (hj.trans ht)

/-- Existence for a single positive count at one arbitrary time on the
tail of the units has the same threshold as uniform lifting of all units,
at every sufficiently large count and every time above its budget. -/
theorem threshold {κ c : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    (∃ j t : ℕ, 0 < j ∧ ∀ᶠ y : ℕ in atTop, y%3 ≠ 0 → Near j t ⌊c*j⌋₊ y) ↔ κ < c := by
  constructor
  · rintro ⟨j,t,hj,h⟩
    have hb := (le_min_iff.mp (necessary h)).2
    have hh := worst_strict hj hκ he
    have hi := worst_gt_length hj
    have hc : 0 ≤ c*(j:ℝ) := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at hb
      omega
    have hl : (worst j:ℝ) ≤ c*j :=
      (show (worst j:ℝ) ≤ ⌊c*j⌋₊ by exact_mod_cast hb).trans (Nat.floor_le hc)
    exact hh.trans_le ((div_le_iff₀ (by positivity : (0:ℝ) < j)).mpr hl)
  · intro hc
    obtain ⟨j,hj,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and (sufficient hκ he hc)).exists
    refine ⟨j,⌊c*j⌋₊,hj,Eventually.of_forall ?_⟩
    exact hs _ _ (le_min le_rfl le_rfl)

end Collatz.Carry.Forced
