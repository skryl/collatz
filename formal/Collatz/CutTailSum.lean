import Collatz.CutTailPeriod

/-!
# Summing inverse squares on arithmetic progressions with one residue excluded
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

/-- One of the three residues of each triple is unavailable. -/
noncomputable def cost (x : ℕ) : ℝ := if x%3 = 2 then 0 else 1/(x:ℝ)^2

theorem cost_nonneg (x : ℕ) : 0 ≤ cost x := by unfold cost; split <;> positivity

noncomputable def remainder (x d : ℝ) := 2/(3*d*x)+5/(7*x^2)

theorem remainder_nonneg {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 ≤ remainder x d := by unfold remainder; positivity

private theorem step_price {x d : ℝ} (hd : 0 < d) (hx : 8*d ≤ x) :
    1/x^2 + 1/(x+d)^2 + remainder (x+3*d) d ≤ remainder x d := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hx
  have h : 0 ≤ 62*d^4+154*d^3*t+34*d^2*t^2+2*d*t^3 := by positivity
  unfold remainder
  field_simp
  linarith only [mul_nonneg hd.le h]

private theorem triple_price {x d : ℕ} (hd : d%3 ≠ 0) (hx : 0 < x) :
    cost x + cost (x+d) + cost (x+2*d) ≤ 1/(x:ℝ)^2+1/((x:ℝ)+d)^2 := by
  have hb {m n : ℕ} (hm : 0 < m) (hl : m ≤ n) :
      1/(n:ℝ)^2 ≤ 1/(m:ℝ)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr hl) _)
  have hl := hb hx (show x ≤ x+d by omega)
  have hu := hb (m:=x+d) (by omega) (show x+d ≤ x+2*d by omega)
  have ht : 0 ≤ 1/((x+2*d:ℕ):ℝ)^2 := by positivity
  rw [← Nat.cast_add]
  have he : x%3 = 2 ∨ (x+d)%3 = 2 ∨ (x+2*d)%3 = 2 := by
    rw [Nat.add_mod x d, Nat.add_mod x (2*d), Nat.mul_mod 2 d 3]
    have hdx := Nat.mod_lt d (by decide : 0 < 3)
    have hxx := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases x%3 <;> interval_cases d%3 <;> first | decide | omega
  unfold cost
  split_ifs <;> first | (exfalso; tauto) | linarith only [ht,hl,hu]

theorem progression {x d : ℕ} (hd : d%3 ≠ 0) (hx : 8*d ≤ x) (N : ℕ) :
    ∑ i ∈ range N, cost (x+i*d) ≤ remainder x d := by
  have hd' : 0 < d := by omega
  induction N generalizing x with
  | zero =>
    rw [range_zero,sum_empty]
    exact remainder_nonneg (by positivity) (by positivity)
  | succ N ih =>
    have hm : 0 < (d:ℝ) := by positivity
    have ha : 8*(d:ℝ) ≤ x := by exact_mod_cast hx
    calc
      _ ≤ ∑ i ∈ range (3+N), cost (x+i*d) := sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega)) (fun _ _ _ => cost_nonneg _)
      _ = cost x + cost (x+d) + cost (x+2*d) +
          ∑ i ∈ range N, cost (x+3*d+i*d) := by
        rw [sum_range_add]
        congr 1
        · simp [sum_range_succ]
        apply sum_congr rfl
        intro i _
        rw [add_mul,add_assoc]
      _ ≤ 1/(x:ℝ)^2+1/((x:ℝ)+d)^2 + remainder (x+3*d:ℕ) d :=
        add_le_add (triple_price hd (by omega)) (ih (by omega))
      _ ≤ _ := by push_cast; exact step_price hm ha

/-- The starting threshold within a residue class need not be an integer. -/
theorem class_sum {d : ℕ} (hd : d%3 ≠ 0) {s : Finset ℕ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x%d = y%d)
    {M v : ℝ} (hm : 8*(d:ℝ) ≤ M) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hx : ∀ x ∈ s, M ≤ v*x) :
    ∑ x ∈ s, cost x ≤ 2/(3*d*M)*v + 5/(7*M^2)*v^2 := by
  have hd' : 0 < d := by omega
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  by_cases hn : s.Nonempty
  · let x := s.min' hn
    have he : x ∈ s := min'_mem s hn
    have hb := hx x he
    have hu : 8*d ≤ x := by
      exact_mod_cast (hm.trans (hb.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hv')))
    let N := s.sup id + 1
    let f (j : ℕ) := x+j*d
    have hsub : s ⊆ (range N).image f := by
      intro y hy
      have hl : x ≤ y := min'_le s y hy
      have hj : y/d ≤ s.sup id := (Nat.div_le_self _ _).trans (le_sup (f:=id) hy)
      refine mem_image.mpr ⟨y/d-x/d,mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hj)),?_⟩
      have hi := Nat.div_add_mod y d
      have hk := Nat.div_add_mod x d
      have hg := hs x he y hy
      dsimp only [f]
      rw [mul_comm, Nat.mul_sub]
      omega
    have hf : Set.InjOn f ↑(range N) := by
      intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_right hd' (Nat.add_left_cancel hij)
    have hx' : 0 < (x:ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      _ ≤ ∑ y ∈ (range N).image f, cost y :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => cost_nonneg _)
      _ ≤ remainder x d := by rw [sum_image hf]; exact progression hd hu N
      _ ≤ _ := by
        unfold remainder
        apply add_le_add
        · field_simp; linarith only [hb]
        · field_simp; linarith only [pow_le_pow_left₀ hp.le hb 2]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]; positivity

theorem all_classes {d : ℕ} (hd : d%3 ≠ 0) {s : Finset ℕ}
    {M : ℝ} (hm : 8*(d:ℝ) ≤ M) (v : Fin d → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1)
    (hx : ∀ x ∈ s, ∀ i : Fin d, x%d = i.val → M ≤ v i*x) :
    ∑ x ∈ s, cost x ≤
      2/(3*d*M)*(∑ i, v i) + 5/(7*M^2)*(∑ i, v i^2) := by
  let f (x : ℕ) : Fin d := ⟨x%d,Nat.mod_lt _ (by omega)⟩
  have hf : ∀ x ∈ s, f x ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hf cost, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine class_sum hd ?_ hm (hv i) (hv' i) ?_
  · intro x hx' y hy'
    exact congrArg Fin.val ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
  · intro x hx'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx'
    exact hx _ h₁ i (congrArg Fin.val h₂)

end Collatz.Cut.Tail
