import Collatz.CarryScale
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging finite digit windows

The depth parameter starts at the fixed lookahead D. Time, depth and
window length index the continuation values and collision probabilities.
All the required time sums are finite.
-/

namespace Collatz.Carry

open Finset
noncomputable section

def mean (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ j ∈ range N, f j) / N

theorem mean_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) :
    mean N f ≤ mean N g :=
  div_le_div_of_nonneg_right (sum_le_sum fun j _ => h j) (Nat.cast_nonneg N)

theorem mean_const {N : ℕ} (hN : 0 < N) (x : ℝ) :
    mean N (fun _ => x) = x := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [mean, sum_const, card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ x h.ne'

theorem mean_bound (N : ℕ) {f : ℕ → ℝ} (h : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) :
    mean N f ∈ Set.Icc (0:ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [mean]
  constructor
  · simpa only [mean_const hN] using mean_mono (N := N) (f := fun _ => 0)
      (g := f) (fun j => (h j).1)
  · simpa only [mean_const hN] using mean_mono (N := N) (g := fun _ => 1)
      (f := f) (fun j => (h j).2)

theorem mean_shift (N a : ℕ) {f : ℕ → ℝ} (h : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) :
    mean N f ≤ mean N (fun j => f (j+a)) + (a:ℝ)/N := by
  unfold mean
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ range (N+a), f j := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_add_right N a)) fun j _ _ => (h j).1
    _ = ∑ j ∈ range a, f j + ∑ j ∈ range N, f (j+a) := by
      rw [Nat.add_comm, sum_range_add]
      simp only [Nat.add_comm a]
    _ ≤ _ := by
      have hu : (∑ j ∈ range a, f j) ≤ a := by
        simpa using sum_le_sum (s := range a) (f := f)
          (g := fun _ => (1:ℝ)) (fun j _ => (h j).2)
      exact (add_le_add_left hu _).trans_eq (add_comm _ _)

theorem mean_add (N : ℕ) (f g : ℕ → ℝ) :
    mean N (fun j => f j + g j) = mean N f + mean N g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (N : ℕ) (f g : ℕ → ℝ) :
    mean N (fun j => f j - g j) = mean N f - mean N g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_mul (N : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    mean N (fun j => x * f j) = x * mean N f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_sum (N m : ℕ) (f : ℕ → ℕ → ℝ) :
    mean N (fun j => ∑ i ∈ range m, f j i) =
    ∑ i ∈ range m, mean N (fun j => f j i) := by
  unfold mean
  rw [sum_comm, sum_div]

/-- An average over starting dates. The first digit index implicitly
includes the fixed extra lookahead. -/
def row (f : ℕ → ℕ → ℕ → ℝ) (N g k : ℕ) := mean N fun j => f j g k

structure Table where
  v : ℕ → ℕ → ℕ → ℝ
  e : ℕ → ℕ → ℕ → ℝ
  vb : ∀ j g k, v j g k ∈ Set.Icc (0 : ℝ) 1
  eb : ∀ j g k, e j g k ∈ Set.Icc (0 : ℝ) 1
  mono : ∀ j g, Monotone (v j g)
  extend : ∀ j g k, v j g k ≤ v j 0 (g+k)
  shift_v : ∀ j g a k, v (j+a) g k ≤ v j (g+a) k
  shift_e : ∀ j g a k, e (j+a) g k ≤ e j (g+a) k

theorem row_shift {f : ℕ → ℕ → ℕ → ℝ}
    (hb : ∀ j g k, f j g k ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ j g a k, f (j+a) g k ≤ f j (g+a) k)
    (N g g' K k : ℕ) (h : g ≤ g') (hu : g' ≤ K) :
    row f N g k ≤ row f N g' k + (K : ℝ)/N := by
  refine (mean_shift N (g'-g) (fun j => hb j g k)).trans (add_le_add ?_ ?_)
  · apply mean_mono
    intro j
    simpa only [Nat.add_sub_of_le h] using hs j g (g'-g) k
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_trans (Nat.sub_le _ _) hu)
      (Nat.cast_nonneg N)

/-- The score at offset i and starting time j is the expected collision
uncertainty at depth r+i times the early continuation value. -/
structure Segment (t : Table) (c k r : ℕ) (γ η C : ℝ) where
  score : ℕ → ℕ → ℝ
  bound : ∀ j i, score j i ∈ Set.Icc (0:ℝ) 1
  lower : ∀ j, γ * r * t.v j r k ≤ ∑ i ∈ range (c*r), score j i
  upper : ∀ j i, i < c*r →
    score j i ≤ η + C * (t.e j (r+i) (k+1) - t.e (j+r) i (k+1)) +
                         (t.v j r (c*r+k) - t.v j (r+i+1) k)

variable {t : Table} {c k r : ℕ} {γ η C : ℝ}

def allowance (t : Table) (c k r N b : ℕ) (η C : ℝ) : ℝ :=
  η + C * (row t.e N (r+c*r) (k+1) - row t.e N b (k+1)) +
    (row t.v N 0 (r+(c*r+k)) - row t.v N 0 k) +
      (3*C+1)*((↑(r+c*r):ℝ)/N)

theorem Segment.averaged (s : Segment t c k r γ η C) {N : ℕ}
    (hN : 0 < N) (hC : 0 ≤ C) {i b : ℕ} (hbi : b ≤ i) (hi : i < c*r) :
    mean N (fun j => s.score j i) ≤ allowance t c k r N b η C := by
  have hi₁ : r+i ≤ r+c*r := by omega
  have hi₂ : r+i+1 ≤ r+c*r := by omega
  have he₁ := row_shift t.eb t.shift_e N (r+i) (r+c*r) (r+c*r) (k+1) hi₁ le_rfl
  have he₂ := row_shift t.eb t.shift_e N b i (r+c*r) (k+1) hbi (by omega)
  have he₃ : row t.e N i (k+1) ≤
      mean N (fun j => t.e (j+r) i (k+1)) + (↑(r+c*r):ℝ)/N :=
    (mean_shift N r (fun j => t.eb j i (k+1))).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right r (c*r)) (Nat.cast_nonneg N)))
  have hv₁ : row t.v N r (c*r+k) ≤ row t.v N 0 (r+(c*r+k)) :=
    mean_mono (fun j => t.extend j r (c*r+k))
  have hv₂ := row_shift t.vb t.shift_v N 0 (r+i+1) (r+c*r) k (by omega) hi₂
  refine (mean_mono (N := N) (fun j => s.upper j i hi)).trans ?_
  rw [mean_add, mean_add, mean_const hN, mean_mul, mean_sub, mean_sub]
  unfold allowance row at *
  linarith only [mul_le_mul_of_nonneg_left he₁ hC, mul_le_mul_of_nonneg_left he₂ hC,
    mul_le_mul_of_nonneg_left he₃ hC, hv₁, hv₂]

private theorem prefix_sum {m b : ℕ} {f : ℕ → ℝ} {a : ℝ} (hb : b < m)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i, b ≤ i → i < m → f i ≤ a) :
    ∑ i ∈ range m, f i ≤ b + m*a := by
  have ha := (hf b).1.trans (hu b le_rfl hb)
  have hx : ∑ i ∈ range b, f i ≤ b := by
    simpa using sum_le_sum (s := range b) (f := f)
      (g := fun _ => (1:ℝ)) (fun i _ => (hf i).2)
  have hy : ∑ i ∈ range (m-b), f (b+i) ≤ (m:ℝ)*a := by
    have hz : ∑ i ∈ range (m-b), f (b+i) ≤ (↑(m-b):ℝ)*a := by
      rw [← nsmul_eq_mul, ← card_range (m-b), ← sum_const, card_range]
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact hu _ (by omega) (by omega)
    exact hz.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m b) ha)
  have hsum := add_le_add hx hy
  rw [← sum_range_add, Nat.add_sub_of_le hb.le] at hsum
  exact hsum

theorem Segment.sum_bound (s : Segment t c k r γ η C) {N b : ℕ}
    (hN : 0 < N) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hr : 0 < r) (hb : b < c*r) :
    γ * row t.v N 0 k ≤ b / (r:ℝ) + (c:ℝ) * allowance t c k r N b η C +
      γ * ((↑(r+c*r):ℝ)/N) := by
  have hl := mean_mono (N := N) s.lower
  rw [mean_mul, mean_sum] at hl
  have hu := prefix_sum hb (fun i => mean_bound N (fun j => s.bound j i))
    (fun _ hbi hi => s.averaged hN hC hbi hi)
  have hm := hl.trans hu
  rw [Nat.cast_mul] at hm
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hx : γ * row t.v N r k ≤ b / (r:ℝ) + (c:ℝ) * allowance t c k r N b η C := by
    apply (mul_le_mul_iff_right₀ hr').mp
    rw [mul_add, mul_div_cancel₀ _ hr'.ne']
    unfold row
    linarith only [hm]
  have hz := row_shift t.vb t.shift_v N 0 r (r+c*r) k (by omega) (Nat.le_add_right _ _)
  linarith only [hx, mul_le_mul_of_nonneg_left hz hγ]

/-- One finite-horizon version of the averaged window estimate.
The last term decays with the number of starting dates. -/
theorem Segment.scale_bound (s : Segment t c k r γ η C) {N b : ℕ}
    (hN : 0 < N) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hr : 0 < r) (hb : b < c*r)
    (hk : 1 ≤ k) :
    γ * row t.v N 0 1 ≤
      b / (r:ℝ) + c * η + (c * (3*C+1)+γ) * (↑(r+c*r):ℝ)/N +
      (c:ℝ) * (row t.v N 0 (r+(c*r+k)) - row t.v N 0 k) +
      (c*C) * (row t.e N (r+c*r) (k+1) - row t.e N b (k+1)) := by
  have hv : row t.v N 0 1 ≤ row t.v N 0 k := mean_mono fun j => t.mono j 0 hk
  refine (mul_le_mul_of_nonneg_left hv hγ).trans
    ((s.sum_bound hN hC hγ hr hb).trans_eq ?_)
  unfold allowance
  ring

/-- Arbitrarily long segments with uniform constants force the mean first
digit defect to vanish, uniformly across all sufficiently long tables. -/
theorem small_first {ι : Type*} (time : ι → ℕ) (t : ι → Table) (c : ℕ)
    (hc : 1 ≤ c) (γ : ℝ) (hγ : 0 < γ)
    (segments : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ B : ℕ, ∃ r T : ℕ, B ≤ r ∧ ∀ i, T ≤ time i →
        Nonempty (Segment (t i) c k r γ η C))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ i, T ≤ time i → row (t i).v (time i) 0 1 ≤ ε := by
  let v (i : ι) (k : ℕ) := row (t i).v (time i) 0 k
  let e (i : ι) (k b : ℕ) := row (t i).e (time i) b (k+1)
  have hv (i : ι) (k : ℕ) : v i k ∈ Set.Icc (0:ℝ) 1 :=
    mean_bound _ fun j => (t i).vb j 0 k
  have he (i : ι) (k b : ℕ) : e i k b ∈ Set.Icc (0:ℝ) 1 :=
    mean_bound _ fun j => (t i).eb j b (k+1)
  have hmono (i : ι) : Monotone (v i) :=
    fun _ _ h => mean_mono fun j => (t i).mono j 0 h
  have step (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ b : ℕ, 1 ≤ b → ∃ K b' T : ℕ, 1 ≤ b' ∧
        ∀ i, T ≤ time i → γ * v i 1 ≤ δ + c * (v i K - v i k) +
          C' * (e i k b' - e i k b) := by
    have hc' : (0:ℝ) < c := Nat.cast_pos.mpr hc
    have hp : 0 < δ / 3 := by linarith
    let u := (δ/3)/(c:ℝ)
    have hu : 0 < u := div_pos hp hc'
    obtain ⟨C,hC,hsegments⟩ := segments k hk u hu
    refine ⟨c*C, mul_nonneg hc'.le hC, ?_⟩
    intro b hb
    obtain ⟨B,hB⟩ := exists_nat_gt (b / (δ/3) : ℝ)
    obtain ⟨r,T,hr,hseg⟩ := hsegments (B+b+1)
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hb' : b < c*r := (show b < r by omega).trans_le (Nat.le_mul_of_pos_left _ hc)
    have h₁ : b / (r:ℝ) ≤ δ/3 := by
      apply (div_le_iff₀ hr').mpr
      rw [mul_comm]
      exact (div_le_iff₀ hp).mp (hB.le.trans (by exact_mod_cast (show B ≤ r by omega)))
    have h₂ : (c:ℝ) * u = δ/3 := mul_div_cancel₀ _ hc'.ne'
    let J := (c * (3*C+1)+γ) * (↑(r+c*r):ℝ)
    obtain ⟨T',hT'⟩ := exists_nat_gt (J / (δ/3))
    refine ⟨r+(c*r+k), r+c*r, T+T'+1, by omega, ?_⟩
    intro i hi
    have h₃ : J / (time i : ℝ) ≤ δ/3 := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
      rw [mul_comm]
      exact (div_le_iff₀ hp).mp (hT'.le.trans
        (by exact_mod_cast (show T' ≤ time i by omega)))
    obtain ⟨s⟩ := hseg i (by omega)
    apply (s.scale_bound (N := time i) (by omega) hC hγ.le (by omega) hb' hk).trans
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    unfold J at h₃
    linarith only [h₁, h₂, h₃]
  obtain ⟨T,hT⟩ := two_scales (time := time) v e (fun i => γ * v i 1)
    c (Nat.cast_nonneg c) hv he hmono step (γ * ε) (mul_pos hγ hε)
  exact ⟨T, fun i hi => (mul_le_mul_iff_right₀ hγ).mp (hT i hi)⟩

end
end Collatz.Carry
