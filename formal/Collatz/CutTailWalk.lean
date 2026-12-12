import Collatz.CutTailSum
import Collatz.CutMoment
import Collatz.CutTailClock

/-!
# A reflected walk controls residues that survive an initial segment
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

noncomputable def weight {t : ℕ} (w : Fin t → Fin 2) :=
  ((169:ℝ)/176)^height t w

theorem weight_pos {t : ℕ} (w : Fin t → Fin 2) : 0 < weight w := by
  unfold weight; positivity

theorem weight_le {t : ℕ} (w : Fin t → Fin 2) : weight w ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem even_step {n : ℕ} (he : n%2 = 0) :
    (shortcut n:ℝ) ≤ ((169:ℝ)/176)^17*n := by
  have h : 2 * shortcut n = n := by simp [shortcut,he]; omega
  have h' : 2 * (shortcut n:ℝ) = n := by exact_mod_cast h
  linarith only [h',Nat.cast_nonneg (α:=ℝ) n]

private theorem odd_step {n : ℕ} (ho : n%2 ≠ 0) (hn : 8192 ≤ n) :
    ((169:ℝ)/176)^10 * shortcut n ≤ n := by
  have h : 2 * shortcut n = 3*n+1 := by simp [shortcut,ho]; omega
  have h' : 2 * (shortcut n:ℝ) = 3*n+1 := by exact_mod_cast h
  have h₁ : (8192:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h',h₁]

/-- Staying above M through time t imposes a lower bound on the
start depending only on its binary residue. -/
theorem walk_bound {M n t : ℕ} (hm : 8192 ≤ M)
    (h : ∀ i ≤ t, M ≤ shortcut^[i] n) : (M:ℝ) ≤ weight (parityWord t n)*n := by
  induction t generalizing n with
  | zero =>
    simpa [weight,height] using (Nat.cast_le (α:=ℝ)).mpr (h 0 le_rfl)
  | succ t ih =>
    have hn : M ≤ n := h 0 (by omega)
    have ht := ih (n:=shortcut n) (fun i hi => by
      rw [← iterate_succ_apply]; exact h _ (by omega))
    have hp : (fun i : Fin t => parityWord (t+1) n i.succ) =
        parityWord t (shortcut n) := by
      funext i
      simp only [parityWord,Fin.val_succ,iterate_succ_apply]
    have he : parityWord (t+1) n 0 = 0 ↔ n % 2 = 0 := by
      simp [Fin.ext_iff,parityWord]
    unfold weight at *
    rw [height,hp]
    let k := height t (parityWord t (shortcut n))
    by_cases h₀ : n % 2 = 0
    · rw [ite_eq_left (he.mpr h₀),pow_add,mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left (even_step h₀) (by positivity))
    rw [ite_eq_right (mt he.mp h₀)]
    by_cases hk : k ≤ 10
    · rw [Nat.sub_eq_zero_of_le hk,pow_zero,one_mul]
      exact_mod_cast hn
    apply ht.trans
    have hl : k = k-10+10 := by omega
    change ((169:ℝ)/176)^k * shortcut n ≤ ((169:ℝ)/176)^(k-10)*n
    conv => lhs; rw [hl,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (odd_step h₀ (hm.trans hn)) (by positivity)

/-- A path ending above the principal cycle after a long time has
not yet entered the verified range at any of these initial steps. -/
theorem survives {M x j t : ℕ} (hm : ∀ n : ℕ, 0 < n → n < M → Reaches n)
    (hx : 0 < x) (hw : 2 < shortcut^[j] x) (ht : t + waitTime M ≤ j) :
    ∀ i ≤ t, M ≤ shortcut^[i] x := by
  intro i hi
  by_contra! h
  have hh := hm _ (Bias.iter_pos hx i) h
  have hb : Clock.shortcutVisit 1 (shortcut^[i] x) ≤ waitTime M :=
    le_sup (f:=Clock.shortcutVisit 1) (mem_range.mpr h)
  have hl : 2 < shortcut^[j-i] (shortcut^[i] x) := by
    rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have ho := before_hit hh hl
  omega

noncomputable def momentCap (M : ℝ) :=
  2/(3*2^21*M)*(2^21*(11661043/100000000)) +
    5/(7*M^2)*(2^21*(5701119/100000000))

theorem moment_bound_of_survival {M : ℕ} (hm : 16777216 ≤ M)
    {s : Finset ℕ} (hs : ∀ x ∈ s, ∀ i ≤ 21, M ≤ shortcut^[i] x) :
    ∑ x ∈ s, cost x ≤ momentCap M := by
  let v : Fin (2^21) → ℝ := fun i => weight (parityEquiv 21 i)
  have h₁ : ∑ i, v i ≤ 2^21*(11661043/100000000) := by
    exact ((parityEquiv 21).sum_comp weight).trans_le mean_one
  have h₂ : ∑ i, v i^2 ≤ 2^21*(5701119/100000000) := by
    exact ((parityEquiv 21).sum_comp (fun w => weight w ^ 2)).trans_le mean_two
  have hv (x : ℕ) (hx : x ∈ s) (i : Fin (2^21)) (hi : x % 2^21 = i.val) :
      (M:ℝ) ≤ v i * x := by
    have he : parityWord 21 x = parityWord 21 i.val :=
      (parityWord_eq_iff _ _ _).mpr (hi.trans (Nat.mod_eq_of_lt i.isLt).symm)
    change (M:ℝ) ≤ weight (parityWord 21 i.val)*x
    rw [← he]
    exact walk_bound (by omega) (hs x hx)
  have h : 8*((2^21:ℕ):ℝ) ≤ M := by exact_mod_cast (show 8*2^21 ≤ M by omega)
  apply (all_classes (by decide) h v (fun _ => (weight_pos _).le) (fun _ => weight_le _) hv).trans
  push_cast
  rw [← show (2:ℝ)^21 = 2097152 by norm_num]
  unfold momentCap
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left h₁
    positivity
  · apply mul_le_mul_of_nonneg_left h₂
    positivity

end Collatz.Cut.Tail
