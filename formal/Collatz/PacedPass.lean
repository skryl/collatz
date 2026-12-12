import Collatz.PassageUniform

/-!
# Digit transfer for variable clocks

For `k ≥ 1024` the reduction by `⌊k/32⌋` binary digits saves enough
time on any clock of at least 33 shortcut steps per digit.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset Collatz.Passage
open scoped Classical

private theorem step (L : ℕ) (hL : 33 ≤ L) (x R N k t : ℕ) (A : Finset ℕ)
    (hN : 2^(x-1) ≤ N) (hu : N ≤ 2^x)
    (hk : 1024 ≤ k) (hx : R + t + 2*k + 1 ≤ x)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ Y : ℕ, 2^R ≤ Y → Y ≤ 2^(x-k/32) →
      avg Y (loss R A (L*(x-k/32))) ≤ B) :
    avg N (loss R A (L*x)) ≤ B +
      (3 / (2:ℝ)^k + (∑ j ∈ range k, Digit.total t j) + (99/100:ℝ)^k) := by
  obtain ⟨M, hm, hl, hh, hY⟩ := schedule x R N k t hN hu (by omega) hx
  have h₀ := Nat.mul_le_mul_right x hL
  have h₁ := Nat.mul_le_mul_right (k/32) hL
  have h₂ : L * (x-k/32) = L*x - L*(k/32) := Nat.mul_sub _ _ _
  let s := L*x-(t+k)
  have hs : L*x = s+(t+k) := by unfold s; omega
  have hd : L*(x-k/32) ≤ s+t := by unfold s; omega
  rw [hs]
  apply (truncate N R t k M A s hm hl hh).trans
  have hn : 0 ≤ ∑ j ∈ range k, Digit.total t j :=
    sum_nonneg fun _ _ => Digit.total_nonneg _ _
  have hpos : 0 ≤ B + 1 / (2:ℝ)^k + ∑ j ∈ range k, Digit.total t j := by positivity
  have ha := avg_upper k (fun u => Digit.sample t (oddInputs k u) M
    (shortcut^[k] u) (loss R A s)) (fun _ => sample_bound _ _ _ _ _ (loss_bound _ _ _))
    hpos (fun u hu' hg => by
      have hl' := hY _ hg
      have he := (loss_mono R A _ _ _ hd).trans (h _ hl'.1 hl'.2)
      apply (row_step R A s t k M _ _ hm (by omega) (entry_lt k u hu')).trans
      exact add_le_add_left (add_le_add_left he _) _)
  apply (add_le_add_left ha _).trans
  exact le_of_eq (by ring)


theorem from_base (L : ℕ) (hL : 33 ≤ L) (a : ℕ) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ R : ℕ, 0 < R → R ≤ V →
      ∀ (A : Finset ℕ) (B : ℝ), 0 ≤ B →
        (∀ x ≤ 2*V, ∀ N : ℕ, 2^R ≤ N → N ≤ 2^x → avg N (loss R A (L*x)) ≤ B) →
          ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x → avg N (loss R A (L*x)) ≤ B + D/(V:ℝ)^a := by
  obtain ⟨C, hc, k₀, hC⟩ := power_error (a+1)
  let c := 100^(10*(a+1+1))
  obtain ⟨D, hd, V₀, hD⟩ := budget a c (max k₀ 1024) ha C hc
  refine ⟨D, hd, V₀, ?_⟩
  intro V hV R hR hr A B hb hbase
  have hp : (0:ℝ) < V := Nat.cast_pos.mpr (by omega)
  let F := B + D / (V:ℝ)^a
  have hsmall (y : ℕ) (hy : V ≤ y) : B ≤ F - D / (y:ℝ)^a := by
    have h : D / (y:ℝ)^a ≤ D / (V:ℝ)^a := by
      apply div_le_div_of_nonneg_left hd (by positivity)
      gcongr
    unfold F
    linarith only [h]
  suffices h : ∀ x : ℕ, V ≤ x → ∀ N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R A (L*x)) ≤ F - D / (x:ℝ)^a by
    intro x N hl hu
    rcases le_total x V with hx | hx
    · exact (hbase x (by omega) N hl hu).trans
        (le_add_of_nonneg_right (by positivity))
    exact (h x hx N hl hu).trans (sub_le_self _ (by positivity))
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hv N hl hu
    by_cases hx : x ≤ 2*V
    · exact (hbase x hx N hl hu).trans (hsmall _ hv)
    by_cases hn : N ≤ 2^(x-1)
    · have h₁ := (loss_mono R A (L*(x-1)) (L*x) N (Nat.mul_le_mul_left L (by omega))).trans
        (ih (x-1) (by omega) (by omega) N hl hn)
      apply h₁.trans
      apply sub_le_sub_left
      have hp' : 0 < x-1 := by omega
      apply div_le_div_of_nonneg_left hd (by positivity)
      gcongr
      omega
    obtain ⟨k, hk, hk₀, ht, hy, he⟩ := hD V hV x (by omega)
    have hi := ih (x-k/32) (by omega) hy
    apply (step L hL x R N k (c*k) A (Nat.le_of_not_ge hn) hu (by omega) (by omega)
      (hb.trans (hsmall _ hy)) hi).trans
    apply (add_le_add_right (hC k (by omega)) _).trans
    linarith only [he]

end Collatz.Barrier.Plan.Paced
