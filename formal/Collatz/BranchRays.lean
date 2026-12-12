import Collatz.BranchDensity

/-!
# Terminal roots divisible by three
-/

namespace Collatz.Branch

open Collatz.Mean Finset Filter Topology
open scoped Classical

def Ray (b n : ℕ) : Prop := ∃ a : ℕ, n = 2^a * b

private theorem ray_count (b N : ℕ) : count (Ray b) (2*N) ≤ count (Ray b) N + 1 := by
  let S := (anchors (Ray b) N).image (fun n => 2*n)
  have hs : anchors (Ray b) (2*N) ⊆ insert b S := by
    intro n hn
    obtain ⟨hn,hu,⟨_ | a,rfl⟩⟩ := mem_anchors.mp hn
    · simp
    · rw [pow_succ',mul_assoc] at hn hu ⊢
      exact mem_insert_of_mem (mem_image.mpr
        ⟨2^a*b,mem_anchors.mpr ⟨by omega, by omega, a, rfl⟩,rfl⟩)
  exact (card_le_card hs).trans ((card_insert_le b S).trans
    (Nat.add_le_add_right card_image_le 1))

theorem ray_density {b : ℕ} {h : ℝ} (hd : HasDensity (Ray b) h) : h = 0 := by
  have hpos : 0 ≤ h := ge_of_tendsto hd (Eventually.of_forall (fun X => by positivity))
  have hlim : Tendsto (fun N : ℕ => (1:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hu : 2*h ≤ h+0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hd.comp h2)) (hd.add hlim)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,← add_div]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ray_count b N) (by positivity)
  linarith

theorem triple_ray {b : ℕ} (hb : 3 ∣ b) : ReachesTarget b = Ray b := by
  funext n
  apply propext
  constructor
  · rintro ⟨k,hk⟩
    induction k generalizing n with
    | zero => exact ⟨0,by simpa using hk⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨a,ha⟩ := ih _ hk
      have hd : 3 ∣ collatz n := ha.symm ▸ dvd_mul_of_dvd_right hb _
      by_cases he : n % 2 = 0
      · simp only [collatz,ite_eq_left he] at ha
        exact ⟨a+1,by rw [pow_succ',mul_assoc]; omega⟩
      · simp only [collatz,ite_eq_right he] at hd
        omega
  · rintro ⟨a,rfl⟩
    induction a with
    | zero => exact ⟨0,by simp⟩
    | succ a ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+1,?_⟩
      rw [Function.iterate_succ_apply,pow_succ',mul_assoc,
        show collatz (2*(2^a*b)) = 2^a*b by simp [collatz]]
      exact hk

theorem triple_zero {b : ℕ} (hb : 3 ∣ b) : HasDensity (ReachesTarget b) 0 := by
  obtain ⟨h,_,hh⟩ := target_density b
  rw [triple_ray hb] at hh ⊢
  rwa [← ray_density hh]

end Collatz.Branch
