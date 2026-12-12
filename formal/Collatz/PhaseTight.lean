import Collatz.PhaseDiffuse

/-!
# A uniform bound for atoms beyond a fixed cutoff

If uniformity failed, one could choose a large atom at arbitrarily
large sample sizes with its location tending to infinity.
-/

namespace Collatz.Phase

open Filter Finset

theorem tail_bound {f : ℕ → ℕ}
    (hf : ∀ {t : ℕ → ℕ}, Tendsto t atTop atTop → ∀ k : ℕ → ℕ,
      Bias.Rare (fun N n => f^[k N] n = t N)) (ε : ℝ) (he : 0 < ε) :
    ∃ B N₀ : ℕ, ∀ N ≥ N₀, ∀ k t : ℕ, B ≤ t →
      (count (fun n => f^[k] n = t) N : ℝ)/N ≤ ε := by
  classical
  by_contra! h
  have hh (i : ℕ) : ∃ N k t : ℕ, i ≤ N ∧ i ≤ t ∧
      ε < (count (fun n => f^[k] n = t) N : ℝ)/N := by
    obtain ⟨N,hN,k,t,ht,hv⟩ := h i i
    exact ⟨N,k,t,hN,ht,hv⟩
  choose M K T hw using hh
  let t (N : ℕ) := if h : N ∈ Set.range M then T (Classical.choose h) else N
  let k (N : ℕ) := if h : N ∈ Set.range M then K (Classical.choose h) else 0
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b, eventually_gt_atTop (∑ i ∈ range b, M i)]
      with N hb hN
    unfold t
    split
    next h =>
      have hm : M (Classical.choose h) = N := Classical.choose_spec h
      have hu : b ≤ Classical.choose h := by
        by_contra! hl
        have := single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
        omega
      exact hu.trans (hw _).2.1
    next _ => exact hb
  have hg := hf ht k
  unfold Bias.Rare at hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.eventually_lt_const he)
  have hm : M N ∈ Set.range M := ⟨N,rfl⟩
  have ha := (hw (Classical.choose hm)).2.2
  rw [show M (Classical.choose hm) = M N from Classical.choose_spec hm] at ha
  have hb := hN (M N) (hw N).1
  simp only [t,k,dite_eq_left hm] at hb
  exact ha.not_ge hb.le

end Collatz.Phase
