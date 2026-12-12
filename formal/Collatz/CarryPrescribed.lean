import Collatz.CarryInterpolation

/-!
# Realizing every slope at and above the entropy root

Choose lengths 2,4,6,... . The cost of block j is the uniform budget
for 2j steps, a fixed two-step adjustment, and the nonnegative excess
needed for a higher mean. Interpolation controls all prefixes.
-/

namespace Collatz.Carry
open Filter Finset
open scoped Topology
noncomputable section

namespace Schedule

def date (j : ℕ) := j*(j+1)

def bill (b : ℝ) (j : ℕ) : ℕ := worst (2*j) + 19 + ⌊b*(2*j+2)⌋₊

def due (b : ℝ) (j : ℕ) := ∑ i ∈ range j, bill b i

theorem date_succ (j : ℕ) : date (j+1) = date j + (2*j+2) := by
  unfold date
  ring

theorem due_succ (b : ℝ) (j : ℕ) : due b (j+1) = due b j + bill b j :=
  sum_range_succ _ _

theorem date_increasing : StrictMono date :=
  strictMono_nat_of_lt_succ fun j => by rw [date_succ]; omega

theorem due_mono (b : ℝ) : Monotone (due b) :=
  monotone_nat_of_le_succ fun j => by rw [due_succ]; omega

theorem possible (b : ℝ) : Possible date (due b) := by
  intro j x hx
  rw [date_succ,due_succ,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact arrive_all hx (by decide) (by decide) (by unfold bill; norm_num; omega)

theorem date_ratio : Tendsto (fun j => (date (j+1):ℝ)/date j) atTop (𝓝 1) := by
  have ht : Tendsto (fun j : ℕ => (2:ℝ)/j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ht.const_add 1
  rw [add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [date,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  field_simp
  ring

theorem bill_limit {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hb : 0 ≤ b) :
    Tendsto (fun j => (bill b j:ℝ)/(2*j+2)) atTop (𝓝 (κ+b)) := by
  have ht : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j (by decide : 0 < 2)) tendsto_id
  have hW : Tendsto (fun j : ℕ => (worst (2*j):ℝ)/(2*j)) atTop (𝓝 κ) := by
    simpa only [Function.comp_def,Nat.cast_mul,Nat.cast_ofNat] using
      (worst_limit hκ he).comp ht
  have hp : Tendsto (fun j : ℕ => (2:ℝ)*j+2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro j
    change (j:ℝ) ≤ _
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hδ (n : ℝ) : Tendsto (fun j : ℕ => n / (2*j+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  have h₁ : Tendsto (fun j : ℕ => (worst (2*j):ℝ)/(2*j+2)) atTop (𝓝 κ) := by
    have h := hW.mul ((hδ 2).const_sub 1)
    rw [sub_zero,mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    field_simp
    ring
  have h₂ : Tendsto (fun j : ℕ => (↑⌊b*(2*j+2)⌋₊:ℝ)/(2*j+2)) atTop (𝓝 b) := by
    have h := (hδ 1).const_sub b
    rw [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
    · intro j
      have hpos : (0:ℝ) < 2*j+2 := by positivity
      apply (le_div_iff₀ hpos).mpr
      rw [sub_mul,div_mul_cancel₀ _ hpos.ne']
      exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
    · intro j
      exact (div_le_iff₀ (by positivity : (0:ℝ) < 2*j+2)).mpr (Nat.floor_le (by positivity))
  simpa only [bill,Nat.cast_add,Nat.cast_ofNat,add_div, add_zero] using ((h₁.add (hδ 19)).add h₂)

theorem due_ratio {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hb : 0 ≤ b) :
    Tendsto (fun j => (due b j:ℝ)/date j) atTop (𝓝 (κ+b)) := by
  apply ratio_limit date_increasing
  simp only [due_succ,date_succ,Nat.cast_add,add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat]
  exact bill_limit hκ he hb

end Schedule

open Schedule

theorem prescribed {x : ℕ} (hx : x % 3 ≠ 0) {κ a : ℝ} (hκ : 1 < κ)
    (he : entropy κ = Real.log 3) (ha : κ ≤ a) :
    ∃ p : Path, p.x 0 = x ∧ Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a) := by
  obtain ⟨p,hx',hp⟩ := follow (possible (a-κ)) date_increasing (due_mono _) rfl
    (by simp [due]) hx
  have h := due_ratio hκ he (sub_nonneg.mpr ha)
  rw [add_sub_cancel] at h
  exact ⟨p,hx',interpolate date_increasing date_ratio h hp⟩

end
end Collatz.Carry
