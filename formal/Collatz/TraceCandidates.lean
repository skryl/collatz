import Collatz.TraceEquivalence

/-!
# A sparse set of possible maxima for the finite trace criterion

At a maximum M of a sufficiently long bounded segment, the last
⌊log₂ M⌋ shortcut steps started at some positive x ≤ 2M. A shorter
segment from u also admits such a witness as soon as M ≥ u², by
prepending even steps to u. It therefore suffices to test the much
smaller set of targets admitting one of these witnesses.
-/

namespace Collatz.Trace

/-- A necessary condition on a candidate maximum. -/
def PeakCandidate (M : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ x ≤ 2 * M ∧ shortcut^[M.log2] x = M

/-- The constant comparison restricted to possible maxima. -/
def CandidatePeakBound (B : ℕ) : Prop :=
  ∀ M > B, Valid M → PeakCandidate M → ∃ P : Test M, P.ratio M M < 3 / 64

/-- Only possible maxima in each selected interval need a small ratio. -/
def CandidateIntervalBound (B : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ R : ℕ, B < R ∧ d ≤ R ∧
    ∀ M : ℕ, R ≤ M → 2 * M ≤ 3 * R → Valid M → PeakCandidate M →
      ∃ P : Test M, P.ratio M M < 1 / d

private theorem halve (n x : ℕ) : shortcut^[n] (2 ^ n * x) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, Function.iterate_succ_apply, shortcut_even, ih]

private theorem growth (k u : ℕ) : shortcut^[k] u ≤ 2 ^ k * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h (m : ℕ) : shortcut m ≤ 2 * m := by unfold shortcut; split <;> omega
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _).trans (Nat.mul_le_mul_left 2 ih)

/-- Read n shortcut steps backwards from the end of a bounded odd path.
The only obstruction is reaching its start before n steps have elapsed. -/
private theorem backwards (p : ℕ → ℕ) (hv : ∀ i, Valid (p i))
    (he : ∀ i, Edge (p i) (p (i + 1))) (M j : ℕ) (hb : ∀ i ≤ j, p i ≤ M) (n : ℕ) :
    (∃ x : ℕ, 0 < x ∧ x ≤ 2 * M ∧ shortcut^[n] x = p j) ∨
      ∃ k < n, j ≤ k ∧ shortcut^[k] (p 0) = p j := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => exact Or.inl ⟨p 0, (hv 0).1, by have := hb 0 le_rfl; omega, rfl⟩
    | succ n => exact Or.inr ⟨0, by omega, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨_ | a, ha, ha'⟩ := he j
    · omega
    rw [pow_succ', mul_assoc] at ha'
    rcases le_or_gt n a with hn | hn
    · left
      have hj := hb j (by omega)
      have hp := (hv (j + 1)).1
      have hsm := Nat.mul_le_mul_right (p (j + 1)) (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      exact ⟨2 ^ n * p (j + 1), by positivity, by omega, halve _ _⟩
    · have hstep : shortcut^[a + 1] (p j) = p (j + 1) := by
        rw [Function.iterate_succ_apply,
          show shortcut (p j) = 2 ^ a * p (j + 1) by simp [shortcut, (hv j).2.1, ha'], halve]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      rcases ih (fun i hi => hb i (by omega)) l with ⟨x, hx, hx', h⟩ | ⟨k, hk, hj, h⟩
      · exact Or.inl ⟨x, hx, hx', by rw [Function.iterate_add_apply, h, hstep]⟩
      · exact Or.inr ⟨a + 1 + k, by omega, by omega, by rw [Function.iterate_add_apply, h, hstep]⟩

/-- A sufficiently long segment, or a sufficiently high excursion from
a fixed start, necessarily ends at a candidate when it ends at its maximum. -/
theorem peakCandidate_of_path (p : ℕ → ℕ) (hv : ∀ i, Valid (p i))
    (he : ∀ i, Edge (p i) (p (i + 1))) (j : ℕ) (hb : ∀ i ≤ j, p i ≤ p j)
    (h : (p j).log2 ≤ j ∨ p 0 ^ 2 ≤ p j) : PeakCandidate (p j) := by
  rcases backwards p hv he (p j) j hb (p j).log2 with hprev | ⟨k, hk, hj, hprev⟩
  · exact hprev
  have hp := (hv 0).1
  have hu : p 0 ≤ 2 ^ k := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← pow_two]
    exact (h.resolve_left (by omega)).trans (hprev ▸ growth k (p 0))
  let l := (p j).log2 - k
  have hl : l + k = (p j).log2 := Nat.sub_add_cancel hk.le
  refine ⟨2 ^ l * p 0, by positivity, ?_, ?_⟩
  · calc
      2 ^ l * p 0 ≤ 2 ^ l * 2 ^ k := Nat.mul_le_mul_left _ hu
      _ = 2 ^ (p j).log2 := by rw [← pow_add, hl]
      _ ≤ p j := Nat.log2_self_le (hv j).1.ne'
      _ ≤ 2 * p j := by omega
  · rw [← hl, Nat.add_comm, Function.iterate_add_apply, halve, hprev]

private theorem exclude_long_segment {B : ℕ} (peak : CandidatePeakBound B)
    (p : ℕ → ℕ) (hv : ∀ i, Valid (p i)) (he : ∀ i, Edge (p i) (p (i + 1)))
    {j : ℕ} (habove : B < p j) (hj : p j ≤ j)
    (hb : ∀ i, j - p j ≤ i → i ≤ j → p i ≤ p j) : False := by
  let q : ℕ → ℕ := fun i => p (j - p j + i)
  have vq (i : ℕ) : Valid (q i) := hv _
  have eq (i : ℕ) : Edge (q i) (q (i + 1)) := he _
  have hm : q (p j) = p j := by simp only [q, Nat.sub_add_cancel hj]
  have bq (i : ℕ) (hi : i ≤ p j) : q i ≤ p j := hb _ (by omega) (by omega)
  have hc : PeakCandidate (p j) := by
    have h := peakCandidate_of_path q vq eq (p j) (fun i hi => (bq i hi).trans hm.ge)
      (Or.inl (by rw [hm]; exact Nat.log2_le_self _))
    rwa [hm] at h
  obtain ⟨P, hP⟩ := peak _ habove (hv j) hc
  apply hP.not_ge
  simpa only [hm] using P.long_path (hv j).1 q vq eq bq

/-- Any bounded failing path would supply a sufficiently long segment
ending at one of the tested maxima. -/
theorem unbounded_of_candidate_peak {B : ℕ} (peak : CandidatePeakBound B)
    (p : ℕ → ℕ) (hv : ∀ i, Valid (p i)) (he : ∀ i, Edge (p i) (p (i + 1)))
    (habove : ∀ i, B < p i) (K j : ℕ) : ∃ i ≥ j, K ≤ p i := by
  induction K generalizing j with
  | zero => exact ⟨j, le_rfl, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨i, hi, hki⟩ := ih (j + K)
    by_contra! hsmall
    have h := hsmall i (by omega)
    have hiK : p i = K := by omega
    apply exclude_long_segment peak p hv he (habove i) (by omega)
    intro t hlo _
    rw [hiK]
    exact Nat.le_of_lt_succ (hsmall t (by omega))

/-- It suffices to check both comparisons at the sparse candidate targets. -/
theorem conjecture_of_candidates {B : ℕ} (hb : Base B) (peak : CandidatePeakBound B)
    (interval : CandidateIntervalBound B) : Conjecture := by
  classical
  intro n hn
  by_contra hf
  obtain ⟨p, hv, hfail, he⟩ := path_of_failure hn hf
  have habove (i : ℕ) : B < p i :=
    lt_of_not_ge (fun h => hfail i (hb _ (hv i).1 h))
  let d := p 0 ^ 2 + p 0 + 22
  have hd : 0 < d := by unfold d; omega
  obtain ⟨R, _, hdR, htest⟩ := interval d hd
  have hit : ∃ i, R ≤ p i := by
    obtain ⟨i, _, h⟩ := unbounded_of_candidate_peak peak p hv he habove R 0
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
  have hup : 2 * p j ≤ 3 * R := by
    have hg := edge_growth (he (j - 1))
    rw [Nat.sub_add_cancel hjpos] at hg
    have := hprev (j - 1) (by omega)
    omega
  have hb' (i : ℕ) (hi : i ≤ j) : p i ≤ p j := by
    rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hprev i h).le.trans hj
  rcases le_total (p j) j with hlong | hshort
  · exact exclude_long_segment peak p hv he (habove j) hlong (fun i _ hi => hb' i hi)
  · have hc := peakCandidate_of_path p hv he j hb' (Or.inr (by unfold d at hdR; omega))
    obtain ⟨P, hP⟩ := htest _ hj hup (hv j) hc
    have hlow := P.short_path hshort p hv he hb'
    have hu : (0 : ℝ) < p 0 := by exact_mod_cast (hv 0).1
    have hd' : (p 0 : ℝ) + 22 ≤ d := by
      exact_mod_cast (show p 0 + 22 ≤ d by unfold d; omega)
    apply hP.not_ge
    apply le_trans _ hlow
    apply le_min
    · exact one_div_le_one_div_of_le hu (by linarith)
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr
      linarith

/-- Restricting both quantifiers to candidates preserves the equivalence. -/
theorem candidate_criterion_iff :
    (∃ B : ℕ, Base B ∧ CandidatePeakBound B ∧ CandidateIntervalBound B) ↔ Conjecture := by
  constructor
  · rintro ⟨_, hb, hp, hi⟩
    exact conjecture_of_candidates hb hp hi
  · intro hc
    obtain ⟨B, hb, hp, hi⟩ := trace_criterion_iff.mpr hc
    refine ⟨B, hb, fun M hM hv _ => hp M hM hv, ?_⟩
    intro d hd
    obtain ⟨R, hR, hdR, ht⟩ := hi d hd
    exact ⟨R, hR, hdR, fun M hlo hhi hv _ => ht M hlo hhi hv⟩

open Finset

/-- Enumerate every candidate in the binary octave by scanning a bounded
range of possible shortcut starts. Oddness and primality to three can be
tested separately. -/
def peakCandidates (n : ℕ) : Finset ℕ :=
  ((range (2 ^ (n + 2))).filter (fun x =>
    0 < x ∧ 2 ^ n ≤ shortcut^[n] x ∧ shortcut^[n] x < 2 ^ (n + 1) ∧
      x ≤ 2 * shortcut^[n] x)).image (shortcut^[n])

theorem mem_peakCandidates {n M : ℕ} :
    M ∈ peakCandidates n ↔ 2 ^ n ≤ M ∧ M < 2 ^ (n + 1) ∧ PeakCandidate M := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨_, hp, hlo, hhi, hs⟩ := mem_filter.mp hx
    have hlog := (Nat.log2_eq_iff ((Nat.two_pow_pos n).trans_le hlo).ne').mpr ⟨hlo, hhi⟩
    exact ⟨hlo, hhi, x, hp, hs, by rw [hlog]⟩
  · rintro ⟨hlo, hhi, x, hp, hs, h⟩
    have hlog := (Nat.log2_eq_iff ((Nat.two_pow_pos n).trans_le hlo).ne').mpr ⟨hlo, hhi⟩
    rw [hlog] at h
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, h⟩
    · rw [pow_succ']
      omega
    · rw [h]
      exact ⟨hp, hlo, hhi, hs⟩

/-- There are at most 12 · 1.932ⁿ candidate targets in the nth octave. -/
theorem peakCandidate_card (n : ℕ) :
    ((peakCandidates n).card : ℝ) ≤ 12 * (483 / 250 : ℝ) ^ n := by
  have hs := shortcut_large_bound n (97 / 56) (239 / 169)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : ((1 + 97 / 56) / (239 / 169) : ℝ) ≤ 483 / 250) n)
    (by norm_num)))
  apply Nat.cast_le.mpr
  apply card_image_le.trans
  exact card_le_card fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2.1⟩

end Collatz.Trace
