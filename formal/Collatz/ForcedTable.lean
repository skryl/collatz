import Collatz.ForcedApprox

/-!
# A finite exact test for the uniform inverse numerator at every later time
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- Check the least positive unit in each ternary class. Both search
ranges are finite. The initial value also has to be a unit. -/
def Test (j m : ℕ) : Prop :=
  ∀ y : ℕ, y < 3^(j+1) → y%3 ≠ 0 →
    ∃ x : ℕ, x < 2^m*3 ∧ x%3 ≠ 0 ∧ shortcut^[m] x = y ∧
      oddInputs m x = j ∧ Barrier.offset m x < 2^m

private theorem offset_lift (m x k : ℕ) :
    Barrier.offset m (x + 2^m*k) = Barrier.offset m x := by
  rw [← Barrier.offset_mod m (x+2^m*k), Nat.add_mul_mod_self_left,
    Barrier.offset_mod]

theorem Near.trim {j m s y : ℕ} (h : Near j (m+s) m y) :
    Near j m m (2^s*y) := by
  obtain ⟨x,hx,rfl,rfl,ha⟩ := h
  obtain ⟨ht,ho⟩ := cut ha
  refine ⟨x,hx,ht,ho.symm,?_⟩
  rwa [Barrier.offset,ht,← ho,← mul_assoc,← pow_add]

/-- At time m the error bound makes downward transfer legal even
for the smallest unit in each residue class. -/
private theorem reduce {j m y z : ℕ} (h : Near j m m y)
    (he : y ≡ z [MOD 3^(j+1)]) (hz : z < 3^(j+1)) (hu : z%3 ≠ 0) :
    ∃ x : ℕ, x < 2^m*3 ∧ x%3 ≠ 0 ∧ shortcut^[m] x = z ∧
      oddInputs m x = j ∧ Barrier.offset m x < 2^m := by
  obtain ⟨x,hx,rfl,hj,ha⟩ := h
  let u := x % (2^m*3)
  let k := x / (2^m*3)
  have hv : u < 2^m*3 := Nat.mod_lt _ (by positivity)
  have heq : x = u + 2^m*(3*k) := by
    rw [← mul_assoc]
    exact (Nat.mod_add_div x (2^m*3)).symm
  rw [heq,oddInputs_lift] at hj
  rw [heq,offset_lift] at ha
  rw [heq,shortcut_lift,hj,← mul_assoc,← pow_succ] at he
  have hmod : shortcut^[m] u ≡ z [MOD 3^(j+1)] := by
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using he
  refine ⟨u,hv,?_,?_,hj,ha⟩
  · rwa [show u%3 = x%3 from Nat.mod_mod_of_dvd _ (dvd_mul_left 3 (2^m))]
  · have h₀ := Barrier.offset_eq m u
    rw [hj] at h₀
    have hb : shortcut^[m] u < 3^(j+1)+1 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2^m by omega)
      rw [← h₀,mul_add,mul_one,pow_succ]
      have h₁ := Nat.mul_le_mul_left (3^j) hv.le
      linarith only [ha,h₁]
    have hn : shortcut^[m] u % 3 ≠ 0 := by
      have ht : shortcut^[m] u % 3 = z%3 := hmod.of_dvd (dvd_pow_self _ (by omega))
      exact ht ▸ hu
    have hn' : shortcut^[m] u ≠ 3^(j+1) := by
      rintro h'
      exact hn (h' ▸ Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega)))
    exact hmod.eq_of_lt_of_lt (by omega) hz

theorem Test.exact {j m : ℕ} (h : Test j m) (y : ℕ) (hy : y%3 ≠ 0) :
    Near j m m y := by
  let p := 3^(j+1)
  let k := y/p
  have hu : y%p%3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd _ (show 3 ∣ p from dvd_pow_self _ (by omega))]
  obtain ⟨x,_,hx,he,hj,ha⟩ := h (y%p) (Nat.mod_lt _ (by unfold p; positivity)) hu
  refine ⟨x+2^m*(3*k),?_,?_,by rw [oddInputs_lift,hj],by rwa [offset_lift]⟩
  · rw [mul_left_comm,Nat.add_mul_mod_self_left]
    exact hx
  · rw [shortcut_lift,he,hj,← mul_assoc,← pow_succ]
    exact Nat.mod_add_div y p

theorem Near.extend {j m t s y : ℕ} (h : Near j t m (2^s*y)) :
    Near j (t+s) m y := by
  obtain ⟨x,hx,he,hj,ha⟩ := h
  have ht' : shortcut^[t+s] x = y := by
    rw [Nat.add_comm,iterate_add_apply,he,(doubles s y).1]
  have ho : oddInputs (t+s) x = j := by
    rw [oddInputs_add_steps,he,(doubles s y).2,Nat.add_zero,hj]
  refine ⟨x,hx,ht',ho,?_⟩
  rw [Barrier.offset,ht',ho,pow_add,mul_assoc,← he,← hj]
  exact ha

theorem Test.later {j m t : ℕ} (h : Test j m) (ht : m ≤ t) (y : ℕ) (hy : y%3 ≠ 0) :
    Near j t m y := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (h.exact _ (unit_double s hy)).extend

theorem test_iff_tail {j m t : ℕ} (ht : m ≤ t) :
    Test j m ↔ ∀ᶠ y : ℕ in atTop, y%3 ≠ 0 → Near j t m y := by
  refine ⟨fun h => Eventually.of_forall (h.later ht),?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  intro h z hz hu
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  obtain ⟨y,hy,hy₃,he⟩ := large_unit hu j s Y
  exact reduce (hY _ hy hy₃).trim he hz hu

theorem Test.mono {j m n : ℕ} (h : Test j m) (hm : m ≤ n) : Test j n := by
  apply (test_iff_tail (le_refl n)).mpr
  refine Eventually.of_forall (fun y hy => ?_)
  obtain ⟨x,hx,ht,ho,he⟩ := h.later hm y hy
  exact ⟨x,hx,ht,ho,he.trans_le (Nat.pow_le_pow_right (by decide) hm)⟩

private theorem has_test (j : ℕ) : ∃ m, Test j m := by
  have hs : 1 < scale 1 (worst 1) := by
    unfold scale
    rw [one_lt_div (by positivity),pow_one]
    have hh : 2 ≤ worst 1 := worst_gt_length (by decide)
    exact lt_of_lt_of_le (by norm_num : (3:ℝ) < 2^2)
      (pow_le_pow_right₀ (by norm_num) hh)
  obtain ⟨K,hK⟩ := table_bound (by decide) (covers_worst 1) hs
  let m := worst 1*(j/1)+K
  exact ⟨m,(test_iff_tail (le_refl m)).mpr
    (Eventually.of_forall (hK j m m (le_min le_rfl le_rfl)))⟩

/-- Smallest number of bits bounding all the minimal numerators. -/
noncomputable def bitsNeeded (j : ℕ) : ℕ := Nat.find (has_test j)

theorem bits_test (j : ℕ) : Test j (bitsNeeded j) := Nat.find_spec (has_test j)

theorem bits_iff (j m : ℕ) : bitsNeeded j ≤ m ↔ Test j m :=
  ⟨fun h => (bits_test j).mono h,fun h => Nat.find_min' _ h⟩

theorem worst_le_bits (j : ℕ) : worst j ≤ bitsNeeded j :=
  (le_min_iff.mp (necessary ((test_iff_tail le_rfl).mp (bits_test j)))).2

theorem bits_limit {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    Tendsto (fun j => (bitsNeeded j:ℝ)/j) atTop (𝓝 κ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    exact (ha.trans (worst_strict hj hκ he)).trans_le (div_le_div_of_nonneg_right
      (by exact_mod_cast worst_le_bits j) (Nat.cast_nonneg j))
  · intro b hb
    obtain ⟨c,hc,hb'⟩ := exists_between hb
    filter_upwards [sufficient hκ he hc,eventually_gt_atTop (0:ℕ)] with j h hj
    have hp : (0:ℝ) < j := by exact_mod_cast hj
    have hc' : 0 < c := lt_trans zero_lt_one (hκ.trans hc)
    have ht : bitsNeeded j ≤ ⌊c*j⌋₊ := (bits_iff _ _).mpr
      ((test_iff_tail le_rfl).mpr (Eventually.of_forall (h _ _ (le_min le_rfl le_rfl))))
    have hn : (bitsNeeded j:ℝ) ≤ c*j :=
      (show (bitsNeeded j:ℝ) ≤ ⌊c*j⌋₊ by exact_mod_cast ht).trans (Nat.floor_le (by positivity))
    exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr hn) hb'

/-- No choice of a common observation time can beat the diagonal
test, even on the tail of the units. -/
theorem bits_iff_some_time (j m : ℕ) :
    bitsNeeded j ≤ m ↔ ∃ t : ℕ, ∀ᶠ y : ℕ in atTop, y%3 ≠ 0 → Near j t m y := by
  rw [bits_iff]
  constructor
  · exact fun h => ⟨m,(test_iff_tail le_rfl).mp h⟩
  · rintro ⟨t,ht⟩
    rcases le_total m t with h|h
    · exact (test_iff_tail h).mpr ht
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨Y,hY⟩ := eventually_atTop.mp ht
    apply (test_iff_tail le_rfl).mpr
    filter_upwards [eventually_ge_atTop Y] with y hy hu
    exact (hY _ (hy.trans (Nat.le_mul_of_pos_left y (show 0 < 2^s by positivity)))
      (unit_double s hu)).extend

def check (j m : ℕ) : Bool :=
  (List.range (3^(j+1))).all fun y =>
    y%3 == 0 || (List.range (2^m*3)).any fun x =>
      decide (x%3 ≠ 0 ∧ shortcut^[m] x = y ∧ oddInputs m x = j ∧
        Barrier.offset m x < 2^m)

theorem check_iff (j m : ℕ) : check j m = true ↔ bitsNeeded j ≤ m := by
  rw [bits_iff]
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true,decide_eq_true_eq]
  unfold Test
  grind

example : check 1 3 = false := by decide +kernel
example : check 1 4 = true := by decide +kernel

end Collatz.Carry.Forced
