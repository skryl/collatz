import Collatz.CutBinary

/-!
# A translation test for convergence

At each fixed cut the high-charge excess is eventually zero precisely
when all positive starts below the corresponding height converge.
A single failure would force linear growth of that excess at every
sufficiently fine fixed ternary cut, with a common lower coefficient.
-/

namespace Collatz.Cut

open Finset

/-- A common coefficient, with a possibly cut-dependent onset. -/
def Grows (a c : ℕ) : Prop := ∃ K : ℕ, ∀ k ≥ K, k ≤ c * excess a k

theorem intermediate (x j u : ℕ) (hu : u ≤ oddInputs j x) :
    ∃ i ≤ j, oddInputs i x = u := by
  induction j with
  | zero =>
    rw [oddInputs] at hu
    exact ⟨0,le_rfl,by rw [oddInputs]; omega⟩
  | succ j ih =>
    by_cases h : u ≤ oddInputs j x
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩
    · refine ⟨j+1,le_rfl,?_⟩
      rw [count_succ] at hu ⊢
      omega

private theorem many_labels {a k P : ℕ}
    (h : ∀ s ∈ Icc (11*k/20+1) (3*k/5), ∃ p ∈ shared k (ternary a k),
      s ≤ p.2 ∧ p.2 ≤ s+P) (hk : 40 ≤ k) :
    k ≤ 40*(P+1) * excess a k := by
  let S := (shared k (ternary a k)).filter fun p => 11*k ≤ 20*p.2
  let I (p : ℕ × ℕ) := Icc (p.2-P) p.2
  have hu : Icc (11*k/20+1) (3*k/5) ⊆ S.biUnion I := by
    intro s hs
    obtain ⟨p,hp,hl,hr⟩ := h s hs
    have := (mem_Icc.mp hs).1
    exact mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,by omega⟩,mem_Icc.mpr ⟨by omega,hl⟩⟩
  have hb : (Icc (11*k/20+1) (3*k/5)).card ≤ S.card * (P+1) := by
    refine ((card_le_card hu).trans card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _p ∈ S, (P+1) := by
        apply sum_le_sum
        intro p _
        unfold I
        rw [Nat.card_Icc]
        omega
      _ = _ := by simp
  change k ≤ 40 * (P+1) * S.card
  rw [mul_assoc, mul_comm (P+1)]
  rw [Nat.card_Icc] at hb
  omega

private theorem forced {a x P C : ℕ} (hx : 0 < x) (hf : Fails x)
    (hs : ∀ k r : ℕ, C+r ≤ k →
      ∃ p ∈ shared k (ternary a k), a + oddInputs r x ≤ p.2 ∧ p.2 ≤ a + oddInputs r x + P) :
    Grows a (40*(P+1)) := by
  refine ⟨40*(a+C+Clock.bits x+1),?_⟩
  intro k hk
  apply many_labels _ (by omega)
  intro s h
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  have := Bias.many_of_fails (k-C) x hx hf
  obtain ⟨i,hi,he⟩ := intermediate x (k-C) (s-a) (by omega)
  obtain ⟨p,hp,hs₁,hs₂⟩ := hs k i (by omega)
  exact ⟨p,hp,by omega,by omega⟩

theorem reduced_failure {a : ℕ} (h : ¬ Resolves a) :
    ∃ x, Small a x ∧ x%3 ≠ 2 ∧ Fails x := by
  classical
  unfold Resolves at h
  push Not at h
  let x := Nat.find h
  have hs : Small a x ∧ Fails x := Nat.find_spec h
  refine ⟨x,hs.1,?_,hs.2⟩
  intro he
  let y := 2*(x/3)+1
  have hy : shortcut y = x := by rw [show y = 2*(x/3)+1 from rfl, shortcut_odd]; omega
  have hl : y < x := by unfold y; omega
  have hv : Small a y :=
    ⟨by unfold y; omega, lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hs.1.2⟩
  exact (Nat.find_min h hl) ⟨hv,fun h => hs.2 (hy ▸ (reaches_shortcut y).mpr h)⟩

/-- A single failed test forces linear excess at that cut and every
finer ternary cut. The proportionality constant is unchanged. -/
theorem grows_above {a : ℕ} (hf : ¬ Resolves a) :
    ∃ c : ℕ, 0 < c ∧ ∀ b ≥ a, Grows b c := by
  obtain ⟨x,hx,hr,hf⟩ := reduced_failure hf
  obtain ⟨d,m,hd,ha,hm,hu,hr,he⟩ := place hx hr
  refine ⟨40*(stepSize d+1), by positivity, ?_⟩
  intro b hb
  obtain ⟨_,h⟩ := recover hd (ha.trans_le hb) hm hu hr he
  exact forced hx.1 hf h

theorem fixed_cut_iff {a : ℕ} (ha : 0 < a) :
    (∃ K : ℕ, ∀ k ≥ K, excess a k = 0) ↔ Resolves a := by
  constructor
  · rintro ⟨K,hK⟩
    by_contra hf
    obtain ⟨c,_,h⟩ := grows_above hf
    obtain ⟨L,hL⟩ := h a le_rfl
    have he := hL (K+L+1) (by omega)
    rw [hK _ (by omega), mul_zero] at he
    omega
  · intro hr
    exact ⟨20*a+10*(range (3^a)).sup (Clock.shortcutVisit 1)+11,
      fun _ hk => excess_zero ha hr (by omega)⟩

theorem small_at_some_cut {x : ℕ} (hx : 0 < x) : ∃ a, Small a x := by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt (x+1 : ℝ) (show (1:ℝ) < 3/2 by norm_num)
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at h
  exact ⟨a,hx,by exact_mod_cast h⟩

/-- Only the finite high-charge excess appears in the asymptotic test.
The required cancellation estimate itself is open. -/
theorem criterion :
    (∀ c A : ℕ, ∃ a ≥ A, ∀ K : ℕ, ∃ k ≥ K, c * excess a k < k) ↔ Conjecture := by
  constructor
  · intro hc x hx
    obtain ⟨a,ha⟩ := small_at_some_cut hx
    by_contra hf
    have hr : ¬ Resolves a := fun h => hf (h x ha)
    obtain ⟨c,_,hg⟩ := grows_above hr
    obtain ⟨b,hb,h⟩ := hc c a
    obtain ⟨K,hK⟩ := hg b hb
    obtain ⟨k,hk,hl⟩ := h K
    exact (hK k hk).not_gt hl
  · intro h c A
    obtain ⟨M,hM⟩ := (fixed_cut_iff (a:=A+1) (by omega)).mpr
      (fun x hx => h x hx.1)
    refine ⟨A+1,by omega,fun K => ⟨M+K+1,by omega,?_⟩⟩
    rw [hM _ (by omega),mul_zero]
    omega

end Collatz.Cut
