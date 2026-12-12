import Collatz.CutUniform

/-!
# Reading an orbit value from a shared endpoint
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

open Carry

/-- The odd count is a+u. The residual is measured from 3^u. -/
def Observed (a k u z : ℕ) : Prop :=
  (3^u+z,a+u) ∈ shared k (ternary a k)

theorem residual_of_shared {a k u y : ℕ} (ha : 0 < a)
    (hp : (y,a+u) ∈ shared k (ternary a k)) :
    ∃ x j : ℕ, Small a x ∧ j ≤ k ∧ oddInputs j x = u ∧
      y = 3^u+shortcut^[j] x := by
  rcases reduce_exact ha hp with h | ⟨x,j,hx,hj,hq,hy⟩
  · simp at h
  simp only at hq hy
  have hu := (Nat.add_left_cancel hq).symm
  exact ⟨x,j,hx,hj,hu,by rwa [←hu]⟩

theorem Observed.origin {a k u z : ℕ} (ha : 0 < a) (hp : Observed a k u z) :
    ∃ x j : ℕ, Small a x ∧ j ≤ k ∧ oddInputs j x = u ∧ z = shortcut^[j] x := by
  obtain ⟨x,j,hx,hj,ho,he⟩ := residual_of_shared ha hp
  exact ⟨x,j,hx,hj,ho,Nat.add_left_cancel he⟩

theorem Observed.pad {a k u z j : ℕ} (hp : Observed a k u z) (hj : k ≤ j) :
    Observed a j u z := pad_shared hp hj

private theorem low_cycle (j : ℕ) : shortcut^[j] 1 = 1 ∨ shortcut^[j] 1 = 2 := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact .inr rfl
    · exact .inl rfl

/-- The cutoff for u depends only on a finite interval of starts,
independently of the bit length. -/
theorem resolved_endpoint {a : ℕ} (ha : 0 < a) (hr : Resolves a) :
    ∃ U : ℕ, ∀ u ≥ U, ∀ k y : ℕ, (y,a+u) ∈ shared k (ternary a k) →
      y = 3^u+1 ∨ y = 3^u+2 := by
  refine ⟨(range (3^a)).sup (Clock.shortcutVisit 1),?_⟩
  intro u hu k y hp
  obtain ⟨x,j,hx,_,ho,he⟩ := residual_of_shared ha hp
  have hb : Clock.shortcutVisit 1 x ≤ (range (3^a)).sup (Clock.shortcutVisit 1) :=
    le_sup (f := Clock.shortcutVisit 1) (mem_range.mpr hx.lt)
  have hj := count_bound j x
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show Clock.shortcutVisit 1 x ≤ j by omega)
  rw [iterate_add_apply,Clock.shortcutVisit_spec ((reaches_iff_shortcut x).mp (hr x hx))] at he
  rcases low_cycle l with h | h
  · exact .inl (by rwa [h] at he)
  · exact .inr (by rwa [h] at he)

/-- Under failure there is a single residual above 8193, at one relative
count within bounded distance of u, simultaneously for all allowed a,k. -/
theorem persistent (hf : ¬ Conjecture) :
    ∃ A P : ℕ, ∀ {κ b : ℝ}, 1 < κ → entropy κ = Real.log 3 → κ < b →
    ∃ D : ℕ, ∀ u : ℕ, ∃ v ∈ Icc u (u+P), ∃ z ≥ 8194, Fails z ∧
      ∀ a k : ℕ, A ≤ a → b*a+(233/147)*u+D ≤ (k:ℝ) → Observed a k v z := by
  obtain ⟨x,a₀,hx,hr,hf',hq⟩ := failed_start hf
  obtain ⟨d,m,hd,_,hm,hu,hr,he⟩ := place hx hr
  refine ⟨d+1,stepSize d,?_⟩
  intro κ b hκ hent hb
  obtain ⟨C,L,ho⟩ := inverse_budget hκ hent hb
  obtain ⟨D,h⟩ := moving_endpoint (by linarith : 0 < b) ho hd hm hu hr he
  refine ⟨D+1,?_⟩
  intro u
  let r := (233*u+146)/147
  obtain ⟨i,hi,he'⟩ := intermediate x r u (by have := hq r; unfold r at *; omega)
  obtain ⟨t,ht,hp⟩ := h i
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  obtain ⟨ht₁,ht₂⟩ := count_step_bound hl x
  have hz : Fails (shortcut^[t] x) := fun h => hf' ((reaches_shortcut_iterate t x).mp h)
  have hpos := Bias.iter_pos hx.1 t
  refine ⟨oddInputs t x,mem_Icc.mpr ⟨by omega,by omega⟩,shortcut^[t] x,?_,hz,?_⟩
  · by_contra! hlt
    exact hz (Phase.reaches_small hpos hlt)
  intro a k ha hk
  apply hp a k ha
  have hi' : 147*(i:ℝ) ≤ 233*u+146 := by
    exact_mod_cast (show 147*i ≤ 233*u+146 by unfold r at hi; omega)
  push_cast at hk
  linarith only [hi',hk]

/-- At this single odd count, the two predicted endpoints cover the
entire intersection. The intersection can be empty. -/
def Clean (a k s : ℕ) : Prop :=
  ∀ y : ℕ, (y,s) ∈ shared k (ternary a k) → y = 3^(s-a)+1 ∨ y = 3^(s-a)+2

def Slice (A P k s : ℕ) : Prop :=
  ∃ a ≥ A, a+P ≤ s ∧ ∀ b ∈ Icc a (a+P), Clean b k s

/-- If all starts converge then one fixed interval of depths works
simultaneously at all large odd counts and all bit lengths. -/
theorem clean_interval (hc : Conjecture) (A P : ℕ) :
    ∃ a ≥ A, ∃ S : ℕ, a+P ≤ S ∧ ∀ s ≥ S, ∀ k : ℕ, ∀ b ∈ Icc a (a+P), Clean b k s := by
  let a := A+1
  have h (b : ℕ) : ∃ U : ℕ, 0 < b → ∀ u ≥ U, ∀ k y : ℕ,
      (y,b+u) ∈ shared k (ternary b k) → y = 3^u+1 ∨ y = 3^u+2 := by
    by_cases hb : 0 < b
    · obtain ⟨U,hU⟩ := resolved_endpoint hb (fun x hx => hc x hx.1)
      exact ⟨U,fun _ => hU⟩
    exact ⟨0,fun hp => (hb hp).elim⟩
  choose U hU using h
  let M := (Icc a (a+P)).sup U
  refine ⟨a,by unfold a; omega,a+P+M,by omega,?_⟩
  intro s hs k b hb y hy
  have hu : U b ≤ M := le_sup hb
  obtain ⟨hl,hr⟩ := mem_Icc.mp hb
  have hp : 0 < a := Nat.succ_pos _
  apply hU b (by omega) (s-b) (by omega) k y
  rwa [Nat.add_sub_of_le (by omega)]

/-- The same total odd count and the same bit length work across the
depth interval. A failure prevents every such interval from being clean. -/
theorem dirty_interval (hf : ¬ Conjecture) :
    ∃ A P : ℕ, ∀ {κ b : ℝ}, 1 < κ → entropy κ = Real.log 3 → κ < b →
      ∃ D : ℕ, ∀ k s : ℕ, b*s+D ≤ (k:ℝ) → ¬ Slice A P k s := by
  obtain ⟨A,P,h⟩ := persistent hf
  refine ⟨A,P,?_⟩
  intro κ b hκ he hb
  obtain ⟨D,hD⟩ := h hκ he hb
  refine ⟨D,?_⟩
  rintro k s hk ⟨a,ha,hs,hc⟩
  let u := s-(a+P)
  obtain ⟨v,hv,z,hz,_,hp⟩ := hD u
  obtain ⟨hl,hr⟩ := mem_Icc.mp hv
  let t := s-v
  have ht : t ∈ Icc a (a+P) := by rw [mem_Icc]; unfold t u at *; omega
  have hv' : t+v = s := by unfold t u at *; omega
  have hu' : (t:ℝ)+u ≤ s := by exact_mod_cast (show t+u ≤ s by omega)
  have h₀ : 233/147 < b := by linarith only [(root_bounds hκ he).1,hb]
  have hi := mul_le_mul_of_nonneg_left hu' (by linarith : 0 ≤ b)
  have hu := mul_le_mul_of_nonneg_right h₀.le (Nat.cast_nonneg (α:=ℝ) u)
  have hhit := hp t k (ha.trans (mem_Icc.mp ht).1) (by linarith only [hi,hu,hk])
  unfold Observed at hhit
  rw [hv'] at hhit
  have ho := hc t ht _ hhit
  rw [show s-t=v by omega] at ho
  omega

/-- A test with integer counts, one length and one odd count at a time. -/
theorem slice_iff :
    (∀ A P K : ℕ, ∃ s ≥ K, ∃ k ≥ 2*s, Slice A P k s) ↔ Conjecture := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨A,P,hd⟩ := dirty_interval hf
    obtain ⟨κ,hκ,_,he⟩ := root_exists
    have h₁ : 1 < κ := by linarith
    obtain ⟨D,hD⟩ := hd h₁ he (b:=5/3) (by linarith [(root_bounds h₁ he).2])
    obtain ⟨s,hs,k,hk,ht⟩ := h A P (3*D)
    apply hD k s _ ht
    have hs' : 3*(D:ℝ) ≤ s := by exact_mod_cast hs
    have hk' : 2*(s:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · intro hc A P K
    obtain ⟨a,ha,S,hS,h⟩ := clean_interval hc A P
    exact ⟨S+K,by omega,2*(S+K),le_rfl,a,ha,by omega,h _ (by omega) _⟩

/-- Prescribe the odd count in advance. It may grow arbitrarily slowly.
The condition tests only a single length at each sample. -/
theorem schedule_iff {κ β : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hβ : 0 < β) (ht : β*κ < 1) (k s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i:ℝ) ≤ β*k i) :
    (∀ A P : ℕ, ∃ᶠ i in atTop, Slice A P (k i) (s i)) ↔ Conjecture := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨A,P,hd⟩ := dirty_interval hf
    obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀' hβ).mpr ht)
    obtain ⟨D,hD⟩ := hd hκ he hb
    have hv : 0 < 1/β-b := sub_pos.mpr hb'
    obtain ⟨K,hK⟩ := exists_nat_gt ((D:ℝ)/(1/β-b))
    apply h A P
    filter_upwards [hu,hs.eventually (eventually_ge_atTop K)] with i hi hu'
    apply hD
    have h₁ := (div_lt_iff₀ hv).mp (hK.trans_le (Nat.cast_le.mpr hu'))
    have h₂ : (s i:ℝ)*(1/β) ≤ k i := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀' hβ]
      exact hi
    linarith only [h₁,h₂]
  · intro hc A P
    obtain ⟨a,ha,S,hS,h⟩ := clean_interval hc A P
    apply Eventually.frequently
    filter_upwards [hs.eventually (eventually_ge_atTop S)] with i hi
    exact ⟨a,ha,hS.trans hi,h _ hi _⟩

end Collatz.Cut
