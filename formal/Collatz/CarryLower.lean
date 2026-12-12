import Collatz.CarryScore
import Collatz.CarryDecode

/-! # Recovering linearly many units of collision uncertainty -/

namespace Collatz.Carry
open Finset
open scoped Classical
noncomputable section

variable {q L c r m e : ℕ} [NeZero q] {θ x : ℝ}

/-- A single finite comparison used for all observations. -/
def PredictAt (q c r e : ℕ) (θ x : ℝ) : Prop :=
  ∀ w : ℝ, 0 ≤ w → w ≤ θ^r → w * (1 + q*x)^(c*r) ≤ x^e / 2

theorem Packet.info_lower {O : Type} (p : Packet O) (s : Stage) (μ : Law s.Ω)
    (hq : q = 3^L) (hp : p.Div q r) (hm : r+c*r ≤ m)
    (hg : p.Good q c r θ) (hx : 0 < x) (hx' : x ≤ 1) (ht : PredictAt q c r e θ x)
    (k : ℕ) :
    (e:ℝ)/2 ≤ ∑ i ∈ range (c*r), (p.window q m (r+i) k s μ).info q := by
  obtain ⟨w,hw,h,h'⟩ := hg.2.2
  have hb := ht _ (sum_nonneg (fun i _ => hw i)) h'
  rw [← ZMod.card q] at hb
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Packet.window_info]
  exact p.law.predicted_on (H := fun i => p.S × ZMod (q^(r+i.val)))
    p.summary (p.word q m r (c*r)) (p.word_inj hq hp hm hg)
    (fun i => p.state q m (r+i.val)) (p.state_causal hq hp (by omega)) w hw h hx hx' hb

variable {s t : Stage} (l : Link q r s t)

theorem Link.on_base
    (hg : ∀ z : s.Ω, 0 < s.law.p z →
      (l.draw (s.obs z) (s.low q r z)).Good q c r θ)
    {u : s.O × ZMod (q^r)} (hu : 0 < (s.base q r).p u) :
    (l.pkt u).Div q r ∧ (l.pkt u).Good q c r θ := by
  obtain ⟨z,hz,hz'⟩ := s.law.push_support _ hu
  rw [← hz]
  exact ⟨⟨s.z z,l.divisible z hz'⟩,hg z hz'⟩

theorem Link.score_lower (hq : q = 3^L) (hm : r+c*r ≤ m)
    (hg : ∀ z : s.Ω, 0 < s.law.p z →
      (l.draw (s.obs z) (s.low q r z)).Good q c r θ)
    (hx : 0 < x) (hx' : x ≤ 1) (ht : PredictAt q c r e θ x)
    (k : ℕ) :
    (e:ℝ)/2 * s.V q r k ≤ ∑ i ∈ range (c*r), l.score m k i := by
  unfold score
  rw [← s.early_expct, ← Law.scale, ← Law.sum_expct]
  apply Law.mono_pos
  intro u hu
  obtain ⟨hp,hg'⟩ := l.on_base hg hu
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((l.pkt u).info_lower s (s.fiber q r u) hq hp hm hg' hx hx' ht k)
    (s.early_bound q r k u).1

end
end Collatz.Carry
