import Collatz.PhaseVisits

/-!
# Uniform phases for moving first-visit targets

Here the target, as well as the phase and observation time, may depend on
the sample size. The frequency of the visiting set need not have a limit.
Only the modulus is fixed.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Passage
open scoped Classical

def Moving (P : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ t j : ℕ → ℕ,
    Tendsto (fun N => (count (fun n => P (t N) n ∧ c (t N) n ≡ j N [MOD d]) N : ℝ)/N -
      (count (P (t N)) N : ℝ)/N/d) atTop (𝓝 0)

private theorem first_index {B d e a b : ℕ} {F : Table} (hf : Family B d e a b F)
    (i z j k : ℕ → ℕ) :
    Tendsto (fun N => avg N (F (i N) (z N) (j N) (k N)) -
      avg N (fun n => ∑ x ∈ range d, F (i N) (z N) x (k N) n) / d)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N₀,h₀⟩ := hf.comparison (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N₀] with N hn
  let g := fun x => avg N (F (i N) (z N) x (k N))
  have hs : avg N (fun n => ∑ x ∈ range d, F (i N) (z N) x (k N) n) =
      ∑ x ∈ range d, g x := by
    unfold g avg
    rw [sum_comm, sum_div]
  have hh (x : ℕ) : |g (j N) - g x| ≤ ε/2 := h₀ N hn _ _ _ _ _ _
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hf.steps
  rw [Real.dist_eq, sub_zero, hs]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change |g (j N) - _| ≤ _
  rw [← mul_div_cancel_left₀ (g (j N)) hp.ne', ← sub_div, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, mul_comm (ε/2)]
  have hc (x : ℝ) : (d:ℝ)*x = ∑ _ ∈ range d, x := by simp
  rw [hc, hc, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hh x)

private theorem endpoint_zero (P : ℕ → ℕ → Prop) :
    Tendsto (fun N => flag (P N) N / N) atTop (𝓝 0) :=
  squeeze_zero (fun N => div_nonneg (flag_bound (P N) N).1 (Nat.cast_nonneg N))
    (fun N => div_le_div_of_nonneg_right (flag_bound (P N) N).2 (Nat.cast_nonneg N))
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem moving_of_step {P : ℕ → ℕ → Prop} {c : ℕ → ℕ → ℕ} (B b : ℕ)
    (hs : ∀ i, ∃ S : Finset ℕ, S.card ≤ B ∧ ∀ n ∉ S, 0 < n ∧
      (P i n ↔ P i (shortcut n)) ∧
      (P i n → c i n = c i (shortcut n) + (1+b*(n%2)))) :
    Moving P c := by
  intro d hd t j
  let G : Table := fun i _z r s => flag (fun n => P i n ∧ c i n ≡ r+b*s [MOD d])
  have hg : Family B d d 0 0 G := by
    refine ⟨hd,hd,fun _ _ _ _ => flag_bound _,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨S,hS,hi⟩ := hs i
      refine ⟨S,hS,?_⟩
      intro n hn z r s
      obtain ⟨hp,hu,hc⟩ := hi n hn
      by_cases h : P i n
      · have h₀ : r+1+b*(s+n%2) = r+b*s+(1+b*(n%2)) := by ring
        simp only [G,flag,hp,shortcut_pos hp,h,hu.mp h,hc h,h₀,
          Nat.ModEq.add_iff_right (Nat.ModEq.refl _)]
      · simp [G,flag,h,mt hu.mpr h]
    · intro i z r s
      funext n
      simp [G,flag,Nat.ModEq,add_right_comm r d]
    · intro i z r s
      funext n
      simp [G,flag,Nat.ModEq,mul_add,← add_assoc]
    · intro u ε he
      exact ⟨0,fun _ _ _ _ _ _ => by simpa [G] using he.le⟩
  have hh (i : ℕ) : (fun n => ∑ x ∈ range d, G i 0 x 0 n) = flag (P i) := by
    funext n
    refine (sum_congr rfl ?_).trans (split_flag (P i) n (c i n) hd)
    intro x _
    by_cases h : 0 < n ∧ P i n ∧ c i n ≡ x [MOD d] <;> simp [G,flag,h]
  have ha := first_index hg t (fun _ => 0) j (fun _ => 0)
  simp only [hh] at ha
  simp only [G,mul_zero,add_zero] at ha
  let Q := fun N n => P (t N) n ∧ c (t N) n ≡ j N [MOD d]
  have he := (ha.add (endpoint_zero Q)).sub
    ((endpoint_zero (fun N => P (t N))).div_const (d:ℝ))
  rw [zero_div, add_zero, sub_zero] at he
  refine he.congr fun N => ?_
  rw [count_eq_avg,count_eq_avg,add_div (avg N (flag (P (t N))))]
  unfold Q
  ring

theorem moving_shortcut : Moving ReachesShortcut shortcutVisit := by
  refine moving_of_step 2 0 ?_
  intro t
  refine ⟨{0,t},?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  intro n hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact ⟨Nat.pos_of_ne_zero hn.1,reachesShortcut_step _ _ hn.2,
    by simpa using shortcutVisit_step_of_ne t n hn.2⟩

theorem moving_ordinary : Moving ReachesTarget visit := by
  refine moving_of_step 3 1 ?_
  intro t
  refine ⟨{0,t,(t-1)/3},?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  intro n hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  have hh : n%2 ≠ 0 → 3*n+1 ≠ t := by omega
  exact ⟨Nat.pos_of_ne_zero hn.1,reachesTarget_step_of_not_skipped t n hn.2.1 hh,
    by simpa using visit_step_of_not_skipped t n hn.2.1 hh⟩

end Collatz.Phase
