import Collatz.MeanPairs

/-!
# Approximate invariance under fixed shifts and dilations

Large inputs in a merged block have equal labels. The two maps
`n ↦ 2*n` and `n ↦ 3*n+2` are handled by one shortcut step,
then the shift estimate removes the offsets.
-/

namespace Collatz.Additive

open Mean Passage Finset

/-- Uniform convergence of the average discrepancy of two tests. -/
def Near {ι : Type} (f : ι → ℕ → ℝ) (u v : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ι,
    (∑ n ∈ range N, |f i (u n) - f i (v n)|) ≤ ε*N

variable {ι : Type} {f : ι → ℕ → ℝ} {u v w : ℕ → ℕ}

theorem Near.symm (h : Near f u v) : Near f v u := by
  intro ε he
  obtain ⟨N₀,h₀⟩ := h ε he
  refine ⟨N₀, fun N hN i => ?_⟩
  simpa only [abs_sub_comm] using h₀ N hN i

theorem Near.trans (h : Near f u v) (g : Near f v w) : Near f u w := by
  intro ε he
  obtain ⟨N₀,h₀⟩ := h (ε/2) (by positivity)
  obtain ⟨N₁,h₁⟩ := g (ε/2) (by positivity)
  refine ⟨max N₀ N₁, fun N hN i => ?_⟩
  refine (sum_le_sum fun n (_ : n ∈ range N) => abs_sub_le (f i (u n)) (f i (v n)) (f i (w n))).trans ?_
  rw [sum_add_distrib]
  linarith only [h₀ N (by omega) i, h₁ N (by omega) i]

/-- Restrict to any fixed arithmetic progression. -/
theorem Near.ap (h : Near f u v) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    Near f (fun n => u (q*n+r)) (fun n => v (q*n+r)) := by
  intro ε he
  let d := q+r
  have hd : 0 < d := by unfold d; omega
  obtain ⟨N₀,h₀⟩ := h (ε/d) (by positivity)
  refine ⟨N₀+1, fun N hN i => ?_⟩
  have hu : (range N).image (fun n => q*n+r) ⊆ range (d*N) := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    rw [mem_range, show d*N = q*N+r*N by unfold d; ring]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hq)
      (Nat.le_mul_of_pos_right _ (by omega))
  have ha := sum_le_sum_of_subset_of_nonneg (f := fun n => |f i (u n) - f i (v n)|)
    hu (fun _ _ _ => abs_nonneg _)
  rw [sum_image (fun m _ n _ h' => Nat.eq_of_mul_eq_mul_left hq
    (Nat.add_right_cancel h'))] at ha
  refine ha.trans ((h₀ _ (le_trans (by omega : N₀ ≤ N) (Nat.le_mul_of_pos_left _ hd)) i).trans_eq ?_)
  rw [Nat.cast_mul]
  field_simp

theorem Near.stride (h : Near f u v) {q : ℕ} (hq : 0 < q) :
    Near f (fun n => u (q*n)) (fun n => v (q*n)) :=
  h.ap hq 0

private theorem paired (N : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range (2*N), g i) = ∑ n ∈ range N, (g (2*n) + g (2*n+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

theorem near_even_odd (he : Near f (fun n => u (2*n)) (fun n => v (2*n)))
    (ho : Near f (fun n => u (2*n+1)) (fun n => v (2*n+1))) : Near f u v := by
  intro ε hε
  obtain ⟨N₀,h₀⟩ := he (ε/2) (by positivity)
  obtain ⟨N₁,h₁⟩ := ho (ε/2) (by positivity)
  refine ⟨max N₀ N₁, fun N hN i => ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N ≤ 2*N))
    (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [paired, sum_add_distrib]
  linarith only [h₀ N (by omega) i,h₁ N (by omega) i]

theorem Near.pre (h : Near f u v) :
    Near f (fun n => u (shortcut n)) (fun n => v (shortcut n)) := by
  apply near_even_odd
  · simpa only [shortcut_even] using h
  · simpa only [shortcut_odd] using h.ap (by decide : 0 < 3) 2


theorem Near.iterate (h : Near f shortcut id) (t : ℕ) :
    Near f (shortcut^[t]) id := by
  induction t with
  | zero =>
    intro ε he
    exact ⟨0, fun N _ _ => by simp; positivity⟩
  | succ t ih =>
    exact ih.pre.trans h

/-- Merged blocks agree after a fixed iterate, uniformly over
every bounded family. -/
theorem after_merge (hf : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1) (r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ t N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ι,
      (∑ n ∈ range N, |f i (shortcut^[t] (n+r)) - f i (shortcut^[t] n)|) ≤ ε*N := by
  obtain ⟨C,hC,h⟩ := balancedMerger_tail
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * (C * (1+((r+1).log2:ℝ))) / ε)
  have hmp : (0:ℝ) < m := lt_trans (by positivity) hm
  let t := m^2
  have ht : 1-(count (BalancedMerger t (r+1)) (2^t) : ℝ)/2^t ≤ ε/2 := by
    have hh := h t (r+1)
    rw [show Real.sqrt t = (m:ℝ) by unfold t; rw [Nat.cast_pow,Real.sqrt_sq hmp.le]] at hh
    apply le_of_mul_le_mul_left _ hmp
    linarith only [hh,(div_lt_iff₀ he).mp hm]
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (2*(2:ℝ)^t/ε)
  refine ⟨t,N₀, fun N hN i => ?_⟩
  let g := fun n => |f i (shortcut^[t] (n+r)) - f i (shortcut^[t] n)|
  have hg (n : ℕ) : g n ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨a,b⟩ := hf i (shortcut^[t] (n+r))
    obtain ⟨c,d⟩ := hf i (shortcut^[t] n)
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h₁ (n : ℕ) (_ : 0*2^t ≤ n) (hw : BalancedMerger t (r+1) n) : g n = 0 := by
    unfold g
    rw [(hw r (by omega)).2, sub_self, abs_zero]
  refine (sum_merger_error 0 t (r+1) N g hg h₁).trans ?_
  rw [Nat.cast_zero, zero_add, one_mul]
  have ha := (div_lt_iff₀ he).mp (h₀.trans_le (Nat.cast_le.mpr hN))
  have hb := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N)
  linarith only [ha,hb]

theorem Near.shifts (h : Near f shortcut id) (hf : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1)
    (r : ℕ) : Near f (fun n => n+r) id := by
  intro ε he
  obtain ⟨t,N₀,h₀⟩ := after_merge hf r (ε/3) (by positivity)
  have ha : Near f (fun n => n+r) (fun n => shortcut^[t] (n+r)) := by
    simpa using (h.iterate t).symm.ap (by decide : 0 < 1) r
  obtain ⟨N₁,h₁⟩ := ha (ε/3) (by positivity)
  obtain ⟨N₂,h₂⟩ := h.iterate t (ε/3) (by positivity)
  refine ⟨N₀+N₁+N₂, fun N hN i => ?_⟩
  have h₃ (n : ℕ) (_ : n ∈ range N) :=
    (abs_sub_le (f i (n+r)) (f i (shortcut^[t] (n+r))) (f i n)).trans
      (add_le_add le_rfl (abs_sub_le _ (f i (shortcut^[t] n)) _))
  refine (sum_le_sum h₃).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  exact (add_le_add (h₁ N (by omega) i) (add_le_add (h₀ N (by omega) i)
    (h₂ N (by omega) i))).trans_eq (by ring)

theorem Near.double (h : Near f shortcut id) : Near f (fun n => 2*n) id := by
  simpa only [shortcut_even, id_eq] using! (h.stride (by decide : 0 < 2)).symm

theorem Near.triple (h : Near f shortcut id) (hf : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1) :
    Near f (fun n => 3*n) id := by
  have h₃ : Near f (fun n => 3*n+2) (fun n => 2*n+1) := by
    simpa only [shortcut_odd, id_eq] using h.ap (by decide : 0 < 2) 1
  exact (((h.shifts hf 2).stride (by decide : 0 < 3)).symm.trans h₃).trans
    (((h.shifts hf 1).stride (by decide : 0 < 2)).trans h.double)

theorem Near.power {q : ℕ} (hq : 0 < q)
    (h : Near f (fun n => q*n) (fun n => n)) (k : ℕ) :
    Near f (fun n => q^k*n) (fun n => n) := by
  induction k with
  | zero =>
    intro ε he
    exact ⟨0, fun N _ _ => by simp; positivity⟩
  | succ k ih =>
    rw [pow_succ', show (fun n => q*q^k*n) = (fun n => q*(q^k*n)) by
      funext n; rw [Nat.mul_assoc]]
    exact (h.stride (pow_pos hq k)).trans ih

theorem Near.dilate (h : Near f shortcut id) (hf : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1)
    (a b r : ℕ) : Near f (fun n => (2^a*3^b)*n+r) id := by
  have h₂ := h.double.power (by decide) a
  have h₃ := (h.triple hf).power (by decide) b
  have h₆ : Near f (fun n => (2^a*3^b)*n) (fun n => n) := by
    simp only [Nat.mul_assoc]
    exact (h₂.stride (by positivity : 0 < 3^b)).trans h₃
  exact ((h.shifts hf r).stride (by positivity : 0 < 2^a*3^b)).trans h₆

end Collatz.Additive
