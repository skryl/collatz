import Collatz.PhaseEnergy
import Collatz.PhaseProfile

/-!
# The half-collision criterion

The collision probability depends only on equality of two endpoint
states. A subsequence of sample sizes is enough, and in the unrestricted
form the common observation time can be chosen freely for each size.
-/

namespace Collatz.Phase

open Filter Topology Mean Clock

variable {k : ℕ → ℕ} {G h : ℝ}

theorem Profile.upper (hg : Profile k G) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity Reaches h) {x : ℝ} (hx : max (h/2) ((1-h)/3) * G^2 < x) :
    ∀ᶠ N in atTop, energy (k N) N < x := by
  let M := max (h/2) ((1-h)/3)
  have hM : 0 ≤ M := le_max_of_le_left (div_nonneg hh.1 (by norm_num))
  let f := fun u : ℝ => (M*G+u)*(G+u)+u
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show ContinuousAt f 0 by unfold f; fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have hf : f 0 < x := by simpa [f,M,sq,mul_assoc] using hx
  obtain ⟨ε,he,hε⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hf)).exists
  have hc := add_nonneg (mul_nonneg hM hg.pos.le) he.le
  obtain ⟨B,N₀,hN₀⟩ := tail_bound (f := shortcut) shortcut_diffuse ε he
  filter_upwards [eventually_ge_atTop N₀,hg.cap hh hp (lt_add_of_pos_right _ he),
    hg.capture B _ (lt_add_of_pos_right _ he)] with N hn hu hb
  exact (energy_split hc he.le hu (hN₀ N hn (k N))).trans_lt
    ((add_le_add (mul_le_mul_of_nonneg_left hb hc) le_rfl).trans_lt hε)

theorem Profile.lower (hg : Profile k G) (hp : HasDensity Reaches h)
    {x : ℝ} (hx : x < (h * G)^2 / 2) :
    ∀ᶠ N in atTop, x < energy (k N) N := by
  have hl := ((hg.one hp 0).pow 2).add ((hg.one hp 1).pow 2)
  rw [show (h*G/2)^2 + (h*G/2)^2 = (h*G)^2/2 by ring] at hl
  filter_upwards [hl.eventually (lt_mem_nhds hx)] with N hn
  exact lt_of_lt_of_le hn (energy_lower (k N) N)

theorem Profile.energy_iff (hg : Profile k G) :
    Tendsto (fun N => energy (k N) N) atTop (𝓝 (G^2 / 2)) ↔ Conjecture := by
  obtain ⟨h,hh,hu,he,hp,_⟩ := subcritical_coverage
  constructor
  · intro ht
    apply he.mp
    by_contra hne
    have hw : max (h/2) ((1-h)/3) * G^2 < G^2/2 := by
      rw [show G^2/2 = 1/2*G^2 by ring]
      exact mul_lt_mul_of_pos_right
        (max_lt (by linarith only [lt_of_le_of_ne hu hne]) (by linarith only [hh]))
        (pow_pos hg.pos _)
    obtain ⟨x,hx,hx'⟩ := exists_between hw
    obtain ⟨N,hN,hN'⟩ := ((hg.upper ⟨hh.le,hu⟩ hp hx).and
      (ht.eventually (lt_mem_nhds hx'))).exists
    exact hN.not_ge hN'.le
  · intro hc
    obtain rfl := he.mpr hc
    refine tendsto_order.mpr ⟨fun x hx => hg.lower hp (by simpa using hx),
      fun x hx => hg.upper ⟨hh.le,hu⟩ hp ?_⟩
    rw [max_eq_left (by norm_num : ((1:ℝ)-1)/3 ≤ 1/2)]
    linarith only [hx]

theorem late_energy_iff (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    Tendsto (fun N => energy (k N) N) atTop (𝓝 (1/2)) ↔ Conjecture := by
  simpa using (late_profile hk).energy_iff

/-- No condition on the observation times, and no prescribed endpoint. -/
theorem collisions_iff :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ k : ℕ, 1/2-ε < energy k N) ↔
      Conjecture := by
  obtain ⟨h,hh,hu,he,hp,_⟩ := subcritical_coverage
  constructor
  · intro hv
    apply he.mp
    by_contra hne
    have ha : max (h/2) ((1-h)/3) < 1/2 :=
      max_lt (by linarith only [lt_of_le_of_ne hu hne]) (by linarith only [hh])
    obtain ⟨x,hx,hx'⟩ := exists_between ha
    have hx₀ : 0 ≤ x := (le_max_of_le_left (div_nonneg hh.le (by norm_num))).trans hx.le
    obtain ⟨N,⟨k,hk⟩,hN⟩ := ((hv _ (sub_pos.mpr hx')).and_eventually
      (uniform_cap ⟨hh.le,hu⟩ hp hx)).exists
    linarith only [hk, energy_upper hx₀ (hN k)]
  · intro hc ε hε
    let w := fun N => 5*bits N
    have hw : Tendsto (cutoff 1 0 w) atTop atTop := by
      apply threshold_atTop w rate_lt_five
      refine tendsto_const_nhds.congr fun N => ?_
      simp only [w, Nat.cast_mul, Nat.cast_ofNat]
      exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (bits_pos N)).ne').symm
    have ht := (late_energy_iff hw).mpr hc
    apply Eventually.frequently
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε))] with N hN
    exact ⟨w N,hN⟩

end Collatz.Phase
