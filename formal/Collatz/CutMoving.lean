import Collatz.CutProfile
import Collatz.CutOffset
import Collatz.PhasePeriodBounds

/-!
# Shared labels when the cut and odd count grow together
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

open Carry

/-- A least positive failure supplies the same slope and the same
binary progression for every finer cut. -/
theorem failed_start (hf : ¬ Conjecture) :
    ∃ x a : ℕ, Small a x ∧ x%3 ≠ 2 ∧ Fails x ∧ ∀ t : ℕ, 147*t ≤ 233*oddInputs t x := by
  have h : ∃ x : ℕ, 0 < x ∧ Fails x := by
    unfold Conjecture at hf
    push Not at hf
    obtain ⟨x,hx,h⟩ := hf
    exact ⟨x,hx,fun ⟨k,hk⟩ => h k hk⟩
  let x := Nat.find h
  have hs : 0 < x ∧ Fails x := Nat.find_spec h
  have hmin (y : ℕ) (hy : 0 < y) (hf : Fails y) : x ≤ y :=
    Nat.find_min' h ⟨hy,hf⟩
  obtain ⟨a,ha⟩ := small_at_some_cut hs.1
  refine ⟨x,a,ha,?_,hs.2,?_⟩
  · intro he
    let y := 2*(x/3)+1
    have hy : shortcut y = x := by rw [show y = 2*(x/3)+1 from rfl, shortcut_odd]; omega
    have hl := hmin y (by unfold y; omega)
      (fun h => hs.2 (hy ▸ (reaches_shortcut y).mpr h))
    unfold y at hl
    omega
  intro t
  have hh : 8192 ≤ x := by
    by_contra! hu
    exact hs.2 (Phase.reaches_small hs.1 (by omega))
  have hskip (i : ℕ) : x ≤ shortcut^[i] x :=
    hmin _ (Bias.iter_pos hs.1 _) (fun he => hs.2 ((reaches_shortcut_iterate i x).mp he))
  have hc : 2^t*8192^(oddInputs t x) ≤ (3*8192+1)^(oddInputs t x) :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (hskip t)).trans
      (Phase.odd_upper 8192 t x (fun i _ => hh.trans (hskip i)))) hs.1
  have hi : (2^t*8192^(oddInputs t x))^147 ≤ (2^233*8192^147)^(oddInputs t x) := by
    apply (Nat.pow_le_pow_left hc _).trans
    rw [← pow_mul,mul_comm _ 147,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (3*8192+1)^147 ≤ (2:ℕ)^233 * 8192^147) _
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm t 147,mul_comm (oddInputs t x) 147] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hi (by positivity))

theorem recover_endpoint {b : ℝ} {C L x d m r h y : ℕ} (hb : 0 < b)
    (ho : InverseBudget b C L) (hm : 0 < m) (hu : 2*m < 3^d)
    (he : m+3^d = 2^d*(x+1)) (hh : h ≤ stepSize d) (hy : y%9 = 2)
    (hz : 3^d*y = 2^(d+(r+h))+m) :
    ∀ a k : ℕ, d < a →
      b*a+((C+reserve L d+d+stepSize d:ℕ):ℝ)+r ≤ (k:ℝ) →
      (3^oddInputs (r+h) x+shortcut^[r+h] x, a+oddInputs (r+h) x) ∈
        shared k (ternary a k) := by
  intro a k ha hk
  let q := a-d-1
  have hq : a = q+1+d := by unfold q; omega
  have hq' : b*q ≤ b*a := mul_le_mul_of_nonneg_left (by exact_mod_cast (show q ≤ a by omega)) hb.le
  have hh' : (h:ℝ) ≤ stepSize d := by exact_mod_cast hh
  push_cast at hk
  let t := k-(reserve L d+d+(r+h))
  have hi : reserve L d+d+(r+h) ≤ k := by
    have ht : (reserve L d:ℝ)+d+(r+h) ≤ k := by
      linarith only [hk,hh', Nat.cast_nonneg (α:=ℝ) C,mul_nonneg hb.le (Nat.cast_nonneg a)]
    exact_mod_cast ht
  have ht : HasOffset q t L := by
    intro i v hv hi'
    apply ho hv
    have h₁ : k ≤ i+(reserve L d+d+(r+h)) := by unfold t at hi'; omega
    have h₂ : (k:ℝ) ≤ i+((reserve L d:ℝ)+d+(r+h)) := by exact_mod_cast h₁
    linarith only [h₂,hq',hk,hh']
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show d+(r+h) ≤ k by omega)
  rw [hq]
  exact endpoint_offset ht hy hz hm hu he (show t + reserve L d ≤ i by unfold t; omega)

/-- Recover the odd count of a fixed start at any cut, with a cost
linear in the cut depth and an additive constant independent of it. -/
theorem moving_endpoint {b : ℝ} {C L x d m : ℕ} (hb : 0 < b)
    (ho : InverseBudget b C L) (hd : 0 < d) (hm : 0 < m) (hu : 2*m < 3^d)
    (hr : m%3 ≠ 0) (he : m+3^d = 2^d*(x+1)) :
    ∃ D : ℕ, ∀ r : ℕ, ∃ t ∈ Icc r (r+stepSize d), ∀ a k : ℕ,
      d < a → b*a+D+r ≤ (k:ℝ) →
      (3^oddInputs t x+shortcut^[t] x, a+oddInputs t x) ∈ shared k (ternary a k) := by
  refine ⟨C+reserve L d+d+stepSize d, ?_⟩
  intro r
  obtain ⟨h,y,hh,hy,hz⟩ := near_power hd hr hu r
  refine ⟨r+h,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  exact recover_endpoint hb ho hm hu he hh hy hz

theorem moving_recover {b : ℝ} {C L x d m : ℕ} (hb : 0 < b)
    (ho : InverseBudget b C L) (hd : 0 < d) (hm : 0 < m) (hu : 2*m < 3^d)
    (hr : m%3 ≠ 0) (he : m+3^d = 2^d*(x+1)) :
    ∃ D : ℕ, ∀ a k r : ℕ, d < a → b*a+D+r ≤ (k:ℝ) →
      ∃ p ∈ shared k (ternary a k),
        a + oddInputs r x ≤ p.2 ∧ p.2 ≤ a + oddInputs r x + stepSize d := by
  obtain ⟨D,h⟩ := moving_endpoint hb ho hd hm hu hr he
  refine ⟨D,?_⟩
  intro a k r ha hk
  obtain ⟨t,ht,hp⟩ := h r
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  obtain ⟨ht₁,ht₂⟩ := count_step_bound hl x
  refine ⟨_,hp a k ha hk,?_⟩
  simp only
  omega

/-- A bounded interval of odd counts contains a label on both sides. -/
def Band (a k s P : ℕ) : Prop :=
  ∃ p ∈ shared k (ternary a k), s ≤ p.2 ∧ p.2 ≤ s+P

private theorem spread {b v : ℝ} {x d D P : ℕ}
    (hv : 0 < v) (hu : ∀ t : ℕ, (t:ℝ) ≤ v*oddInputs t x)
    (h : ∀ a k r : ℕ, d < a → b*a+D+r ≤ (k:ℝ) → Band a k (a + oddInputs r x) P)
    (a k s : ℕ) (ha : d < a) (hs : a ≤ s)
    (hk : b*a+v*((s:ℝ)-a)+(D+1:ℕ) ≤ (k:ℝ)) : Band a k s P := by
  let u := s-a
  have hu' : (u:ℝ) = (s:ℝ)-a := Nat.cast_sub hs
  let t := ⌈v*u⌉₊
  have ht : (t:ℝ) < v*u+1 := Nat.ceil_lt_add_one (by positivity)
  have hlo : u ≤ oddInputs t x :=
    Nat.cast_le.mp (le_of_mul_le_mul_left ((Nat.le_ceil _).trans (hu t)) hv)
  obtain ⟨i,hi,he⟩ := intermediate x t u hlo
  rw [← hu'] at hk
  push_cast at hk
  have hh : (i:ℝ) ≤ t := by exact_mod_cast hi
  have hp := h a k i ha (by linarith only [ht,hh,hk])
  rwa [he,Nat.add_sub_of_le hs] at hp

/-- The same cut threshold and gap work at every slope above κ.
The additive cost can depend on the slope. -/
theorem moving_band (hf : ¬ Conjecture) :
    ∃ A P : ℕ, ∀ {κ b : ℝ}, 1 < κ → entropy κ = Real.log 3 → κ < b →
      ∃ D : ℕ, ∀ a k s : ℕ, A ≤ a → a ≤ s →
        b*a+(233/147)*((s:ℝ)-a)+D ≤ (k:ℝ) → Band a k s P := by
  obtain ⟨x,a₀,hx,hr,_,hq⟩ := failed_start hf
  obtain ⟨d,m,hd,_,hm,hu,hr,he⟩ := place hx hr
  refine ⟨d+1,stepSize d,?_⟩
  intro κ b hκ hent hb
  obtain ⟨C,L,ho⟩ := inverse_budget hκ hent hb
  obtain ⟨D,h⟩ := moving_recover (by linarith : 0 < b) ho hd hm hu hr he
  have hh (t : ℕ) : (t:ℝ) ≤ (233/147)*oddInputs t x := by
    have hi : 147*(t:ℝ) ≤ 233*(oddInputs t x:ℝ) := by exact_mod_cast hq t
    linarith
  exact ⟨D+1,fun a k s ha => spread (by norm_num) hh (b:=b) (d:=d) (D:=D) h a k s ha⟩

/-- Without a hypothesis on convergence, the start 1 gives a smaller
region. Its cost per additional odd input is two. -/
theorem unconditional_band {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hb : κ < b) :
    ∃ D : ℕ, ∀ a k s : ℕ, 2 ≤ a → a ≤ s →
      b*a+2*((s:ℝ)-a)+D ≤ (k:ℝ) → Band a k s 18 := by
  obtain ⟨C,L,ho⟩ := inverse_budget hκ he hb
  obtain ⟨D,h⟩ := moving_recover (by linarith : 0 < b) ho (x:=1) (m:=1) (d:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hh (t : ℕ) : (t:ℝ) ≤ 2*oddInputs t 1 := by
    exact_mod_cast (show t ≤ 2*oddInputs t 1 by have := Bias.ones t; omega)
  exact ⟨D+1,fun a k s ha => spread (by norm_num) hh (b:=b) (d:=1) (D:=D) h a k s ha⟩

end Collatz.Cut
