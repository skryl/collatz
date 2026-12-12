import Collatz.BiasBlock

/-!
# Counting consecutive odd inputs after the central time
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

def doubles : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => doubles t (shortcut n) + if n % 4 = 3 then 1 else 0

theorem doubles_eq (t n : ℕ) :
    doubles t n = ((range t).filter fun i => shortcut^[i] n % 4 = 3).card := by
  induction t generalizing n with
  | zero => simp [doubles]
  | succ t ih =>
    rw [doubles,ih]
    simp only [card_filter]
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    rfl

theorem double_step (n : ℕ) :
    n%4 = 3 ↔ n%2 = 1 ∧ shortcut n % 2 = 1 := by
  unfold shortcut
  split <;> omega

theorem doubles_le (t n : ℕ) : doubles t n ≤ t := by
  rw [doubles_eq]
  exact (card_filter_le _ _).trans (card_range _).le

theorem doubles_lower (t n : ℕ) :
    2 * oddInputs t n ≤ t + doubles t n + n%2 := by
  induction t generalizing n with
  | zero => simp [oddInputs]
  | succ t ih =>
    have := ih (shortcut n)
    have he := double_step n
    rw [oddInputs,doubles]
    split <;> omega

private theorem cycle (u : ℕ) : shortcut^[u] 1 = 1 ∨ shortcut^[u] 1 = 2 := by
  induction u with
  | zero => exact Or.inl rfl
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · rw [h]; exact Or.inr rfl
    · rw [h]; exact Or.inl rfl

private theorem after_hit {τ i n : ℕ} (hi : τ ≤ i) (he : shortcut^[τ] n = 1) :
    shortcut^[i] n % 4 ≠ 3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm, Function.iterate_add_apply,he]
  rcases cycle j with h|h <;> rw [h] <;> decide

theorem doubles_upper (m t n : ℕ) (hn : ReachesShortcut 1 n) :
    doubles t (shortcut^[m] n) ≤ shortcutVisit 1 n - m := by
  rw [doubles_eq]
  refine le_trans (card_le_card ?_) (card_range (shortcutVisit 1 n - m)).le
  intro i hi
  obtain ⟨_,he⟩ := mem_filter.mp hi
  rw [← Function.iterate_add_apply] at he
  apply mem_range.mpr
  by_contra! h
  exact after_hit (by omega) (shortcutVisit_spec hn) he

noncomputable def pairs (N t n : ℕ) : ℝ := doubles t (shortcut^[center N] n)

theorem pairs_lower (N t n : ℕ) : block N t n ≤ pairs N t n + 1 := by
  let z := shortcut^[center N] n
  have he : 2 * oddInputs t z ≤ t + doubles t z + 1 :=
    le_trans (doubles_lower _ _) (Nat.add_le_add_left (by omega) _)
  have hu : 2 * (oddInputs t z:ℝ) ≤ t + (doubles t z:ℝ) + 1 := by exact_mod_cast he
  exact sub_le_iff_le_add.mpr (by linarith only [hu] :
    2 * (oddInputs t z:ℝ) ≤ (doubles t z:ℝ) + 1 + t)

theorem pairs_upper {N n : ℕ} {w : ℕ → ℝ} (hw : 1 ≤ w N)
    (h : Reaches n) (hb : ¬Bad w 1 N n) (t : ℕ) :
    pairs N t n ≤ 2*w N := by
  have ht : ReachesShortcut 1 n := (reaches_iff_shortcut n).mp h
  have hs := (good_target ht hb).1
  apply le_trans (Nat.cast_le.mpr (doubles_upper (center N) t n ht))
  rcases le_total (center N) (shortcutVisit 1 n) with hl|hl
  · rw [Nat.cast_sub hl]
    linarith only [hs,hw,center_lt N]
  · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero]
    linarith only [hw]

/-- The same two-sided comparison for the signed sum and the unsigned
number of consecutive odd pairs. -/
structure Observable (F : ℕ → ℕ → ℕ → ℝ) : Prop where
  bound : ∀ N t n, |F N t n| ≤ t
  good : ∀ (w : ℕ → ℝ) (N n : ℕ), 1 ≤ w N → BlocksGood w N n → ¬ Bad w 1 N n →
    ∀ t : ℕ, 2*w N ≤ (t:ℝ) →
      (Reaches n → |F N t n| ≤ 11*w N) ∧
      (Fails n → (t:ℝ) - 44*w N ≤ 4*F N t n)

theorem block_observable : Observable block := by
  refine ⟨fun _ _ _ => mag _ _,?_⟩
  intro w N n hw hb _ t ht
  have h := hb t ht
  constructor
  · exact fun hn => (h.1 hn).trans (by linarith only [hw])
  · exact fun hn => le_of_lt (by linarith only [h.2 hn,hw])

theorem pairs_observable : Observable pairs := by
  refine ⟨?_,?_⟩
  · intro N t n
    rw [pairs,abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr (doubles_le _ _)
  intro w N n hw hb hn t ht
  have h := hb t ht
  constructor
  · intro hr
    have hp : 0 ≤ pairs N t n := Nat.cast_nonneg _
    rw [abs_of_nonneg hp]
    exact (pairs_upper hw hr hn t).trans (by linarith only [hw])
  · intro hf
    linarith only [h.2 hf,hw,pairs_lower N t n]

end Collatz.Bias
