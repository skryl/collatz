import Collatz.TraceFlow
import Collatz.TracePath

/-!
# Finite tests on a maximum and on sparse multiplicative intervals

All traces may depend on the candidate maximum. A constant ratio bound
excludes bounded failing paths, while only a sparse sequence of intervals
needs a small ratio to exclude unbounded paths.
-/

namespace Collatz.Trace

def Base (B : ℕ) : Prop := ∀ x : ℕ, 0 < x → x ≤ B → Reaches x

/-- A bound tested at every odd unit above the verified floor. -/
def PeakBound (B : ℕ) : Prop :=
  ∀ M > B, Valid M → ∃ P : Test M, P.ratio M M < 3/64

/-- The stricter bound need only hold on whole intervals at arbitrarily
large locations. The same trace need not serve both tests. -/
def IntervalBound (B : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ R : ℕ, B < R ∧ d ≤ R ∧
    ∀ M : ℕ, R ≤ M → 2*M ≤ 3*R → Valid M → ∃ P : Test M, P.ratio M M < 1/d

private theorem long_segment {M j : ℕ} (P : Test M) (p : ℕ → ℕ)
    (hv : ∀ i, Valid (p i)) (he : ∀ i, Edge (p i) (p (i+1)))
    (hj : M ≤ j) (hm : p j = M) (hb : ∀ i, j-M ≤ i → i ≤ j → p i ≤ M) :
    3/64 ≤ P.ratio M M := by
  have hM : 0 < M := hm ▸ (hv j).1
  have h := P.long_path hM (fun i => p (j-M+i)) (fun i => hv _) (fun i => he _)
    (by intro i hi; apply hb <;> omega)
  simpa only [Nat.sub_add_cancel hj, hm] using h

/-- Repeated use of the long-segment bound forces every tail to reach
arbitrarily high levels. This proof need not identify a period. -/
theorem unbounded_of_peak {B : ℕ} (peak : PeakBound B) (p : ℕ → ℕ)
    (hv : ∀ i, Valid (p i)) (he : ∀ i, Edge (p i) (p (i+1)))
    (habove : ∀ i, B < p i) (K j : ℕ) : ∃ i ≥ j, K ≤ p i := by
  induction K generalizing j with
  | zero => exact ⟨j, le_rfl, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨i, hi, hki⟩ := ih (j+K)
    by_contra! hsmall
    have h := hsmall i (by omega)
    have hiK : p i = K := by omega
    obtain ⟨P, hp⟩ := peak K (hiK ▸ habove i) (hiK ▸ hv i)
    apply hp.not_ge
    apply long_segment P p hv he (by omega) hiK
    intro t hlo _
    exact Nat.le_of_lt_succ (hsmall t (by omega))

theorem conjecture_of_intervals {B : ℕ} (hb : Base B) (peak : PeakBound B)
    (interval : IntervalBound B) : Conjecture := by
  classical
  intro n hn
  by_contra hf
  obtain ⟨p, hv, hfail, he⟩ := path_of_failure hn hf
  have habove (i : ℕ) : B < p i :=
    lt_of_not_ge (fun h => hfail i (hb _ (hv i).1 h))
  let d := p 0 + 22
  have hd : 0 < d := by unfold d; omega
  obtain ⟨R, _, hdR, htest⟩ := interval d hd
  have hit : ∃ i, R ≤ p i := by
    obtain ⟨i, _, h⟩ := unbounded_of_peak peak p hv he habove R 0
    exact ⟨i, h⟩
  let j := Nat.find hit
  have hj : R ≤ p j := Nat.find_spec hit
  have hprev (i : ℕ) (hi : i < j) : p i < R := lt_of_not_ge (Nat.find_min hit hi)
  have hjpos : 0 < j := by
    by_contra! hz
    have : j = 0 := by omega
    rw [this] at hj
    unfold d at hdR
    omega
  have hup : 2*p j ≤ 3*R := by
    have hg := edge_growth (he (j-1))
    rw [Nat.sub_add_cancel hjpos] at hg
    have := hprev (j-1) (by omega)
    omega
  rcases le_total (p j) j with hlong | hshort
  · obtain ⟨P, hP⟩ := peak _ (habove j) (hv j)
    apply hP.not_ge
    apply long_segment P p hv he hlong rfl
    intro i _ hi
    rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hprev i h).le.trans hj
  · obtain ⟨P, hP⟩ := htest _ hj hup (hv j)
    have hlow := P.short_path hshort p hv he (by
      intro i hi
      rcases hi.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (hprev i h).le.trans hj)
    have hu : (0 : ℝ) < p 0 := by exact_mod_cast (hv 0).1
    have hd' : (d : ℝ) = p 0 + 22 := by simp [d]
    apply hP.not_ge
    apply le_trans _ hlow
    apply le_min
    · exact one_div_le_one_div_of_le hu (by linarith)
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr
      linarith

private theorem ratio_small {M : ℕ} (hM : 0 < M) (P : Test M)
    (h : P.W M M ^ 2 ≤ (M : ℝ) * P.c ^ 2)
    {r : ℝ} (hr : 0 < r) (hcut : 1 < M * r^2) :
    P.ratio M M < r := by
  have hmc : (0 : ℝ) < M * P.c := mul_pos (by positivity) P.pos
  apply (div_lt_iff₀ hmc).mpr
  have hs := mul_lt_mul_of_pos_left hcut (show (0 : ℝ) < M * P.c ^ 2 by
    have := P.pos; positivity)
  have hsq : P.W M M ^ 2 < (r * (M * P.c))^2 := by
    linarith only [h, hs]
  nlinarith only [hsq, mul_pos hr hmc]

/-- A stronger single inequality gives both tests. The hypothesis is a
sufficient condition and can fail even on convergent orbits. -/
theorem conjecture_of_pass {B : ℕ} (hB : 455 ≤ B) (hb : Base B)
    (h : ∀ M > B, Valid M → Pass M) : Conjecture := by
  apply conjecture_of_intervals hb
  · intro M hM hv
    obtain ⟨P, ht⟩ := h M hM hv
    have hm : (456 : ℝ) ≤ M := by exact_mod_cast (show 456 ≤ M by omega)
    exact ⟨P, ratio_small hv.1 P ht (by norm_num) (by linarith)⟩
  · intro d hd
    refine ⟨B + d^2 + d + 1, by omega, by omega, ?_⟩
    intro M hl _ hv
    obtain ⟨P, ht⟩ := h M (by omega) hv
    refine ⟨P, ratio_small hv.1 P ht (by positivity) ?_⟩
    have hm : (d : ℝ)^2 < M := by exact_mod_cast (show d^2 < M by omega)
    rw [div_pow, one_pow, ← mul_div_assoc, div_eq_mul_inv]
    rw [mul_one, ← div_eq_mul_inv]
    exact (one_lt_div (by positivity)).mpr hm

end Collatz.Trace
