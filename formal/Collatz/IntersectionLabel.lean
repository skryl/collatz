import Collatz.IntersectionAtoms

/-!
# Reducing independent first landings to comparison of single labels
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

open Phase Branch

variable {f g : ℕ → ℕ} {R u v k l m x y : ℕ}

/-- Give each start that misses its deadline a distinct value, using disjoint
sets of values on the two sides. Such values cannot produce a spurious match. -/
noncomputable def label (f : ℕ → ℕ) (R u v k side n : ℕ) : ℕ :=
  if Seen f R u v k n then least n else 2^R+1+2*n+side

theorem seen_low (hf : Allowed f) (hx : Seen f R u v k x) : least x ≤ 2^R := by
  obtain ⟨_,i,_,hi⟩ := hx
  exact least_low ((enter_iff hf R x).mp ⟨i,hi⟩)

theorem label_match (hf : Allowed f) (hg : Allowed g) :
    label f R u v k 0 x = label g R u v l 1 y ↔
      Seen f R u v k x ∧ Seen g R u v l y ∧ least x = least y := by
  unfold label
  by_cases h : Seen f R u v k x
  · have ha := seen_low hf h
    by_cases h' : Seen g R u v l y
    · simp [h,h']
    simp [h,h']
    omega
  by_cases h' : Seen g R u v l y
  · have hb := seen_low hg h'
    simp [h,h']
    omega
  simp [h,h']
  omega

theorem label_frequency (hm : m ≤ 2^R) (N side : ℕ) :
    frequency (label f R u v k side) N m =
      (count (Labelled f R u v m k) N : ℝ)/N := by
  have he : (fun n => label f R u v k side n = m) = Labelled f R u v m k := by
    funext n
    unfold Labelled label
    by_cases h : Seen f R u v k n
    · simp [h]
    simp [h]
    omega
  rw [frequency,he]

theorem outside_frequency (hf : Allowed f) (hm : 2^R < m) (N side : ℕ) :
    frequency (label f R u v k side) N m ≤ 1/(N:ℝ) := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  suffices count (fun n => label f R u v k side n = m) N ≤ 1 by exact_mod_cast this
  have uniq (n : ℕ) (h : label f R u v k side n = m) : 2^R+1+2*n+side = m := by
    unfold label at h
    split_ifs at h with hs
    · have := seen_low hf hs
      omega
    exact h
  apply card_le_one.mpr
  intro i hi j hj
  have h₁ := uniq _ (mem_anchors.mp hi).2.2
  have := uniq _ (mem_anchors.mp hj).2.2
  omega

variable {a : ℕ → ℝ} {δ : ℝ}

theorem label_uniform (hf : Allowed f) (hd : ∀ z, HasDensity (Component z) (a z))
    (he : 0 < δ) (h : ∀ᶠ N : ℕ in atTop, ∀ y, frequency (first R) N y ≤ δ)
    (u v side : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k m,
      |frequency (label f R u v k side) N m - a m * profile f N k| ≤ 2*δ := by
  have hb (m : ℕ) (hm : m ∈ range (2^R+1)) :
      ∀ᶠ N : ℕ in atTop, ∀ k,
      |frequency (label f R u v k side) N m - a m * profile f N k| ≤ 2*δ := by
    obtain ⟨b,hb,hb'⟩ := retained_density R m
    have ht := (entry_tracks hf R u v m).uniform hb hb' (positive_rate f) he
    have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
    obtain ⟨hl,hu⟩ := retained_mass (hd m) hb' h
    filter_upwards [ht] with N hn
    intro k
    rw [label_frequency hm']
    have hp := (profile_mem f N k)
    have h₁ := mul_nonneg hl hp.1
    have h₂ := (mul_le_of_le_one_right hl hp.2).trans hu
    have h₃ := abs_lt.mp (hn k)
    unfold profile at *
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,he]
  have ht : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [(eventually_all_finset _).mpr hb,ht.eventually_lt_const he] with N hn hn'
  intro k m
  by_cases hm : m ≤ 2^R
  · exact hn m (mem_range.mpr (Nat.lt_succ_of_le hm)) k
  have ha := large_mass (hd m) h (lt_of_not_ge hm)
  have hb' := component_nonneg hd m
  have hp := profile_mem f N k
  have hl := mul_nonneg hb' hp.1
  have hu := (mul_le_of_le_one_right hb' hp.2).trans ha
  have hi := outside_frequency (u := u) (v := v) (k := k) hf (lt_of_not_ge hm) N side
  have hj : 0 ≤ frequency (label f R u v k side) N m := by unfold frequency; positivity
  apply abs_le.mpr
  constructor <;> linarith only [he,hn',hl,hu,hi,hj]

theorem matching_uniform (hf : Allowed f) (hg : Allowed g)
    (hd : ∀ z, HasDensity (Component z) (a z)) (hs : HasSum a 1)
    (he : 0 < δ) (h : ∀ᶠ N : ℕ in atTop, ∀ y, frequency (first R) N y ≤ δ)
    (u v : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
    |matchRate (label f R u v k 0) (label g R u v l 1) N -
      (∑' m, a m ^ 2) * profile f N k * profile g N l| ≤ 4*δ := by
  have hb (s : Finset ℕ) : ∑ z ∈ s, a z ≤ 1 :=
    (hs.summable.sum_le_tsum s fun m _ => component_nonneg hd m).trans_eq hs.tsum_eq
  have ht : Tendsto (fun r => ∑ m ∈ range r, a m * a m) atTop (𝓝 (∑' m, a m ^ 2)) := by
    simpa only [pow_two] using (component_squares hd hs).hasSum.tendsto_sum_nat
  filter_upwards [label_uniform hf hd he h u v 0,label_uniform hg hd he h u v 1] with N h₁ h₂
  intro k l
  convert match_approx (by positivity) (h₁ k) (h₂ l) (profile_mem g N l)
    (component_nonneg hd) hb ht using 1
  ring

end Collatz.Intersection
