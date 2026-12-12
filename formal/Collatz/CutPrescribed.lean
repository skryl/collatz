import Collatz.CutMoving

/-!
# Prescribing a single odd count, with the cut chosen anew on each interval
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

open Carry

/-- This is an integer condition on a pair of finite images. -/
def AtCount (a k s : ℕ) : Prop := ∃ p ∈ shared k (ternary a k), p.2 = s

theorem atCount_iff (a k s : ℕ) :
    AtCount a k s ↔
      ((Trace.jointImage k 0 k).filter fun p => p.2 = s).card <
      ((Trace.jointImage k (ternary a k) k).filter fun p => p.2 = s).card := by
  rw [translated_card k _ (ternary_le _ _) (fun q => q = s), Nat.lt_add_right_iff_pos,
    card_pos]
  simp [AtCount,Finset.Nonempty]

/-- Doubling both starts preserves both coordinates of the label. -/
theorem pad_shared {a k j : ℕ} {p : ℕ × ℕ} (h : p ∈ shared k (ternary a k))
    (hj : k ≤ j) : p ∈ shared j (ternary a j) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hd (w : ℕ) : label (k+e) (2^e*w) = label k w := by
    rw [label,label,iterate_add_apply,(coast w e).1, Nat.add_comm,oddInputs_add_steps,
      (coast w e).1,(coast w e).2,zero_add]
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy',he⟩ := mem_shared.mp h
  refine mem_shared.mpr ⟨⟨_,lt_ternary_iff.mpr ?_,(hd x).trans hx'⟩,
    _,ternary_le_iff.mpr ?_,?_,(hd y).trans he⟩
  · rw [mul_left_comm,add_comm k,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (lt_ternary_iff.mp hx) (by positivity)
  · rw [mul_left_comm,add_comm k,pow_add]
    exact Nat.mul_le_mul_left _ (ternary_le_iff.mp hy)
  · rw [add_comm k,pow_add]
    exact Nat.mul_lt_mul_of_pos_left hy' (by positivity)

/-- If the prescribed count rises by at most one at each step, a label
slightly above the target is eventually tested at its exact count. -/
theorem follow {s : ℕ → ℕ} (hs : ∀ i, s (i+1) ≤ s i+1)
    {a k P l : ℕ} (hh : Band a k (s k) P) (hl : k ≤ l) (hm : s k+P ≤ s l) :
    ∃ j ∈ Icc k l, AtCount a j (s j) := by
  obtain ⟨p,hp,hlo,hhi⟩ := hh
  have h : ∃ j, k ≤ j ∧ p.2 ≤ s j := ⟨l,hl,hhi.trans hm⟩
  let j := Nat.find h
  have hj : k ≤ j ∧ p.2 ≤ s j := Nat.find_spec h
  have hjl : j ≤ l := Nat.find_min' h ⟨hl,hhi.trans hm⟩
  refine ⟨j,mem_Icc.mpr ⟨hj.1,hjl⟩,p,pad_shared hp hj.1,?_⟩
  rcases hj.1.eq_or_lt with h₀ | h₀
  · rw [h₀] at hlo
    exact hj.2.antisymm hlo
  have h₁ : ¬ (k ≤ j-1 ∧ p.2 ≤ s (j-1)) := Nat.find_min h (by change j-1 < j; omega)
  have h₂ := hs (j-1)
  rw [Nat.sub_add_cancel (by omega)] at h₂
  omega

private theorem absorb {c : ℝ} (hc : c < 1) (D : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, c*k+D ≤ (k:ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((D:ℝ)/(1-c))
  refine ⟨K,?_⟩
  intro k hk
  have ht := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp (hK.trans_le (Nat.cast_le.mpr hk))
  linarith

theorem subcritical_band (hf : ¬ Conjecture) :
    ∃ A P : ℕ, ∀ {κ β : ℝ}, 1 < κ → entropy κ = Real.log 3 → 0 < β → β*κ < 1 →
      ∃ K : ℕ, ∀ k ≥ K, ∀ a s : ℕ, A ≤ a → a ≤ s → (s:ℝ) ≤ β*k → Band a k s P := by
  obtain ⟨A,P,h⟩ := moving_band hf
  refine ⟨A,P,?_⟩
  intro κ β hκ he hβ ht
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀' hβ).mpr ht)
  obtain ⟨D,hD⟩ := h hκ he hb
  obtain ⟨K,hK⟩ := absorb ((lt_div_iff₀ hβ).mp hb') D
  refine ⟨K,?_⟩
  intro k hk a s ha hs hu
  have hl : 233/147 < b := by linarith only [(root_bounds hκ he).1,hb]
  apply hD a k s ha hs
  have hu' := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ b)
  have hv := mul_le_mul_of_nonneg_right hl.le
    (sub_nonneg.mpr (Nat.cast_le.mpr hs : (a:ℝ) ≤ s))
  linarith only [hK k hk,hu',hv]

/-- On a fixed resolved cut every odd count more than a bounded
amount above half the bit length is excluded. -/
theorem fixed_absence {a : ℕ} (ha : 0 < a) (hr : Resolves a) :
    ∃ C : ℕ, ∀ k s : ℕ, k+C ≤ 2*s → ¬ AtCount a k s := by
  refine ⟨2*a+(range (3^a)).sup (Clock.shortcutVisit 1)+2,?_⟩
  rintro k s hs ⟨p,hp,rfl⟩
  rcases reduce ha hp with hh | ⟨x,j,hx,hj,he⟩
  · omega
  have := small_count hr hx j
  omega

/-- The cut can depend on the interval. Its depth stays fixed during
the interval. We prescribe one odd count at each bit length. -/
def Gaps (s : ℕ → ℕ) : Prop :=
  ∀ A P K : ℕ, ∃ k ≥ K, ∃ a ≥ A, a ≤ s k ∧ ∀ j ∈ Icc k (k+P), ¬ AtCount a j (s j)

/-- The general test only needs a unit upper bound on upward jumps
and eventual growth by at least P over some fixed interval length. -/
theorem prescribed_iff {κ β : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hβ : 0 < β) (ht : β*κ < 1) (s : ℕ → ℕ)
    (hu : ∀ᶠ k in atTop, (s k:ℝ) ≤ β*k)
    (hl : ∀ C : ℕ, ∀ᶠ k in atTop, k+C ≤ 2*s k)
    (hs : ∀ i, s (i+1) ≤ s i+1)
    (hg : ∀ P : ℕ, ∃ m : ℕ, ∀ᶠ k in atTop, s k+P ≤ s (k+m)) :
    Gaps s ↔ Conjecture := by
  constructor
  · intro hh
    by_contra hf
    obtain ⟨A,P,h⟩ := subcritical_band hf
    obtain ⟨K,hK⟩ := h hκ he hβ ht
    obtain ⟨m,hm⟩ := hg P
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hu.and hm)
    obtain ⟨k,hk,a,ha,ha',hn⟩ := hh A m (K+L)
    obtain ⟨hu',hg'⟩ := hL k (by omega)
    obtain ⟨j,hj,hj'⟩ := follow hs (hK k (by omega) a (s k) ha ha' hu') (by omega) hg'
    exact hn j hj hj'
  · intro h A P K
    obtain ⟨C,hC⟩ := fixed_absence (a:=A+1) (by omega) (fun x hx => h x hx.1)
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hl (C+2*A+2))
    let k := K+L
    have hk : L ≤ k := by unfold k; omega
    have := hL k hk
    refine ⟨k,by unfold k; omega,A+1,by omega,by omega,?_⟩
    intro j hj
    have hj' := (mem_Icc.mp hj).1
    have := hL j (by omega)
    exact hC j (s j) (by omega)

/-- A purely integer version. A counterexample would rule out every
long enough gap at once for all depths A ≤ a ≤ floor(3k/5). -/
theorem three_fifths_iff : Gaps (fun k => 3*k/5) ↔ Conjecture := by
  obtain ⟨κ,hκ,_,he⟩ := root_exists
  have h₁ : 1 < κ := by linarith
  refine prescribed_iff h₁ he (β:=3/5) (by norm_num) ?_ _ ?_ ?_ ?_ ?_
  · linarith [(root_bounds h₁ he).2]
  · filter_upwards with k
    have hi : 5*((3*k/5:ℕ):ℝ) ≤ 3*(k:ℝ) := by
      rw [mul_comm]
      exact_mod_cast Nat.div_mul_le_self (3*k) 5
    linarith
  · intro C
    filter_upwards [eventually_ge_atTop (5*C+10)] with k hk
    omega
  · intro i
    omega
  · intro P
    exact ⟨2*P,Eventually.of_forall (fun _ => by omega)⟩

end Collatz.Cut
