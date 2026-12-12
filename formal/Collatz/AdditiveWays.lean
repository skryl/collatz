import Collatz.AdditiveCenters
import Collatz.AdditiveCounts

/-!
# A pointwise limit law for every sufficiently large prescribed sum
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

/-- The denominator counts nonnegative triples. The qualifying
representations themselves always have positive coordinates. -/
noncomputable def proportion (N : ℕ) (P Q R : ℕ → Prop) : ℝ :=
  (ways N P Q R : ℝ) / (((N:ℝ)+1)*(N+2)/2)

theorem proportion_pos (N : ℕ) (P Q R : ℕ → Prop) :
    0 < proportion N P Q R ↔
      ∃ i j k, i+j+k=N ∧ (0 < i ∧ P i) ∧ (0 < j ∧ Q j) ∧ (0 < k ∧ R k) := by
  rw [← ways_pos,proportion,lt_div_iff₀ (by positivity),zero_mul,Nat.cast_pos]

theorem Factors.proportion_le {N : ℕ} {P Q R : ℕ → Prop} {u v w ε : ℝ}
    (h : Factors (N+1) ε (fun n => flag P n) (fun n => flag Q n) (fun n => flag R n)
      u v w) (he : 0 < ε) :
    |proportion N P Q R - u*v*w| ≤ 2*ε := by
  have ht := h.1 N
  rw [← ways_eq,volume] at ht
  have hq : |(ways N P Q R : ℝ) - u*v*w * (((N:ℝ)+1)*(N+2)/2)| ≤ ε*((N:ℝ)+1)^2 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast at ht ⊢
    exact ht
  unfold proportion
  rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : 0 < ((N:ℝ)+1)*(N+2)/2),
    div_le_iff₀ (by positivity)]
  rw [mul_comm _ (u*v*w)]
  apply hq.trans
  linarith only [mul_pos he (show 0 < (N:ℝ)+1 by positivity)]

theorem ways_limit {P Q R : ℕ → ℕ → Prop} {u v w : ℕ → ℝ} {a b c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      Factors (N+1) ε (fun n => flag (P N) n) (fun n => flag (Q N) n)
        (fun n => flag (R N) n) (u N) (v N) (w N))
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (hw : Tendsto w atTop (𝓝 c)) :
    Tendsto (fun N => proportion N (P N) (Q N) (R N)) atTop (𝓝 (a*b*c)) := by
  have hzero : Tendsto (fun N => proportion N (P N) (Q N) (R N) - u N*v N*w N)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hd : 0 < ε/3 := by positivity
    filter_upwards [h _ hd] with N hn
    rw [Real.dist_eq, sub_zero]
    exact (hn.proportion_le hd).trans_lt (by linarith)
  simpa only [sub_add_cancel,zero_add] using hzero.add ((hu.mul hv).mul hw)

def HasLabel (P : ℕ → Prop) (u : ℝ) : Prop :=
  (∃ B, Label B (flag P)) ∧ HasDensity P u

/-- Positive starts of any three fixed types behave independently
when the sum is prescribed and tends to infinity. -/
theorem three_sets {P Q R : ℕ → Prop} {u v w : ℝ}
    (hp : HasLabel P u) (hq : HasLabel Q v) (hr : HasLabel R w) :
    Tendsto (fun N => proportion N P Q R) atTop (𝓝 (u*v*w)) := by
  obtain ⟨⟨b,hb⟩,hu⟩ := hp
  obtain ⟨⟨c,hc⟩,hv⟩ := hq
  obtain ⟨⟨d,hd⟩,hw⟩ := hr
  let i : Labels b := ⟨(flag P,u),hb,(density_iff _ _).mp hu⟩
  let j : Labels c := ⟨(flag Q,v),hc,(density_iff _ _).mp hv⟩
  let k : Labels d := ⟨(flag R,w),hd,(density_iff _ _).mp hw⟩
  refine ways_limit (P := fun _ => P) (Q := fun _ => Q) (R := fun _ => R)
    ?_ tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((label_approx b).products (label_approx c) (label_approx d) ε he)
  filter_upwards [eventually_ge_atTop K] with N hn
  exact hK (N+1) (by omega) i j k

end Collatz.Additive
