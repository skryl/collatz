import Collatz.TraceCandidates
import Collatz.TraceOptimal

/-!
# Detecting a cycle maximum by a change of optimal ratio

The depth M recurrence already ranges over every simple path below
the ceiling M. More depth helps only if a path can return to M. At
a nontrivial cycle maximum, an extra lap gives a strict improvement.
-/

namespace Collatz.Trace

open Finset

/-- Odd steps on positive units. -/
structure UnitPath (p : ℕ → ℕ) : Prop where
  valid : ∀ i, Valid (p i)
  edge : ∀ i, Edge (p i) (p (i+1))

/-- A positive length return to M, with no larger value on the way. -/
def CycleMaximum (M : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ) (j : ℕ), UnitPath p ∧ p 0 = M ∧ p j = M ∧
    0 < j ∧ j ≤ M ∧ ∀ i ≤ j, p i ≤ M

private def History (M n y : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, UnitPath p ∧ p n = y ∧ ∀ i ≤ n, p i ≤ M

private theorem edge_unique {x y z : ℕ} (vy : Valid y) (vz : Valid z)
    (hy : Edge x y) (hz : Edge x z) : y = z := by
  obtain ⟨a, _, ha⟩ := hy
  obtain ⟨b, _, hb⟩ := hz
  have step (u v c d : ℕ) (hu : u % 2 = 1) (hle : c ≤ d)
      (h : 2 ^ c * u = 2 ^ d * v) : u = v := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, mul_assoc] at h
    have he := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases e with
    | zero => simpa using he
    | succ e => rw [pow_succ', mul_assoc] at he; omega
  rcases le_total a b with hab | hba
  · exact step y z a b vy.2.1 hab (ha.symm.trans hb)
  · exact (step z y b a vz.2.1 hba (hb.symm.trans ha)).symm

private theorem shifted_eq {p : ℕ → ℕ} (hp : UnitPath p) {i j : ℕ}
    (h : p i = p j) (d : ℕ) : p (i+d) = p (j+d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply edge_unique (hp.valid _) (hp.valid _) (hp.edge (i+d))
    rw [ih]
    exact hp.edge _

private theorem history_zero {M y : ℕ} (hy : y ≤ M) (vy : Valid y) : History M 0 y := by
  let U := {x : ℕ // Valid x}
  have h (u : U) : ∃ v : U, Edge u.1 v.1 := by
    obtain ⟨v, hv, he⟩ := valid_successor u.2.2.1
    exact ⟨⟨v, hv⟩, he⟩
  let f (u : U) := Classical.choose (h u)
  let u : U := ⟨y, vy⟩
  refine ⟨fun i => (f^[i] u).1, ⟨fun i => (f^[i] u).2, ?_⟩, rfl, ?_⟩
  · intro i
    rw [Function.iterate_succ_apply']
    exact Classical.choose_spec (h _)
  · intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact hy

private theorem history_succ {M n x y : ℕ} (h : History M n x) (he : Edge x y)
    (hy : y ≤ M) (vy : Valid y) : History M (n+1) y := by
  obtain ⟨p, hp, rfl, hb⟩ := h
  have hj := edge_unique (hp.valid (n+1)) vy (hp.edge n) he
  refine ⟨p, hp, hj, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | hl
  · rwa [hj]
  · exact hb i (by omega)

/-- With M+1 successive positive values at most M, a repetition must
propagate to the final value. -/
private theorem cycle_of_history {M : ℕ} (h : History M M M) : CycleMaximum M := by
  obtain ⟨p, hp, hm, hb⟩ := h
  have hcard : (Icc 1 M).card < (range (M+1)).card := by simp
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := p)
    hcard (by
      intro i hi
      exact mem_Icc.mpr ⟨(hp.valid i).1, hb i (by simpa using hi)⟩)
  rw [mem_range] at hi hj
  obtain ⟨a, b, hab, hbM, heq⟩ :
      ∃ a b, a < b ∧ b ≤ M ∧ p a = p b := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, by omega, he⟩
    · exact ⟨j, i, hgt, by omega, he.symm⟩
  let s := a + (M-b)
  have hs : p s = M := (shifted_eq hp heq (M-b)).trans (by rwa [Nat.add_sub_of_le hbM])
  refine ⟨fun i => p (s+i), b-a, ⟨fun i => hp.valid _, fun i => hp.edge _⟩,
    hs, ?_, by omega, by omega, ?_⟩
  · change p (s + (b-a)) = M
    rwa [show s + (b-a) = M by unfold s; omega]
  · exact fun i hi => hb _ (by unfold s; omega)

/-- Leaving room for longer paths has no effect if there is no history
of length n under the ceiling. -/
private theorem stable_without_history {M y : ℕ} (n t : ℕ) (hy : y ≤ M) (vy : Valid y)
    (hh : ¬ History M n y) : optimalRatio M (n+t) y = optimalRatio M n y := by
  induction n generalizing y with
  | zero => exact (hh (history_zero hy vy)).elim
  | succ n ih =>
    rw [Nat.succ_add, optimalRatio, optimalRatio]
    apply sup'_congr _ rfl
    intro x hx
    rcases (mem_options vy).mp hx with rfl | ⟨hb, vx, he⟩
    · simp [optionRatio]
    · have hs := ih hb vx (fun h => hh (history_succ h he hy vy))
      simp only [optionRatio, hs]

theorem optimal_stable {M : ℕ} (hv : Valid M) (h : ¬ CycleMaximum M) (t : ℕ) :
    optimalRatio M (M+t) M = optimalRatio M M M :=
  stable_without_history M t le_rfl hv (fun hh => h (cycle_of_history hh))

private theorem predecessor_large {x y : ℕ} (hy : 7 ≤ y) (vx : Valid x)
    (vy : Valid y) (he : Edge x y) : 7 ≤ x := by
  by_contra! hx
  have h₁ : Valid 1 := by unfold Valid; decide
  have h : Edge x 1 := by
    rcases (show x = 1 ∨ x = 5 by unfold Valid at vx; omega) with rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  have := edge_unique vy h₁ he h
  omega

/-- All finite ratios above the two smallest units are strictly below
the fixed point of the branch update. -/
theorem optimal_lt_threshold (M t : ℕ) {y : ℕ} (hy : 7 ≤ y) (vy : Valid y) :
    optimalRatio M t y < 3 / 16 := by
  have hy' : 7 ≤ (y : ℝ) := by exact_mod_cast hy
  have h₀ : 1 / (y : ℝ) < 3 / 16 := by
    apply (div_lt_iff₀ (by linarith : 0 < (y : ℝ))).mpr
    linarith
  induction t generalizing y with
  | zero => exact h₀
  | succ t ih =>
    rw [optimalRatio]
    apply (sup'_lt_iff _).mpr
    intro x hx
    rcases (mem_options vy).mp hx with rfl | ⟨_, vx, he⟩
    · rw [optionRatio, ite_eq_left rfl]; exact h₀
    · have hx₁ := predecessor_large hy vx vy he
      have hx' : 7 ≤ (x : ℝ) := by exact_mod_cast hx₁
      have hx₀ : 0 < (x : ℝ) := by linarith
      have hi := ih hx₁ vx hx' (by rw [div_lt_iff₀ hx₀]; linarith)
      rw [optionRatio, ite_eq_right vx.1.ne', div_lt_iff₀ (by positivity)]
      linarith only [mul_lt_mul_of_pos_left hi hx₀]

private theorem optimal_succ_le (M t y : ℕ) :
    optimalRatio M t y ≤ optimalRatio M (t+1) y := by
  induction t generalizing y with
  | zero =>
    rw [optimalRatio, optimalRatio]
    have h := le_sup' (optionRatio y (optimalRatio M 0)) (zero_mem_options M y)
    rw [optionRatio, ite_eq_left rfl] at h
    exact h
  | succ t ih =>
    rw [optimalRatio, optimalRatio]
    apply sup'_le
    intro x hx
    refine le_trans ?_ (le_sup' _ hx)
    unfold optionRatio
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (ih x) (by positivity)) le_rfl) (by positivity)

theorem optimal_mono (M y : ℕ) : Monotone (fun t => optimalRatio M t y) :=
  monotone_nat_of_le_succ (fun t => optimal_succ_le M t y)

private theorem edge_bound {M x y : ℕ} (t : ℕ) (hx : x ≤ M)
    (vx : Valid x) (vy : Valid y) (he : Edge x y) :
    (3 * (x : ℝ) + 1) * (3/16 - optimalRatio M (t+1) y) ≤
       3 * x * (3/16 - optimalRatio M t x) := by
  have h := le_sup' (optionRatio y (optimalRatio M t))
    ((mem_options (M := M) vy).mpr (Or.inr ⟨hx, vx, he⟩))
  rw [optionRatio, ite_eq_right vx.1.ne', div_le_iff₀ (by positivity)] at h
  rw [optimalRatio]
  linarith only [h]

private theorem path_deficit {M : ℕ} (hM : 7 ≤ M) {p : ℕ → ℕ}
    (hp : UnitPath p) (h₀ : p 0 = M) (j : ℕ) (hb : ∀ i ≤ j, p i ≤ M) :
    (3 * (M : ℝ) + j) * (3/16 - optimalRatio M (M+j) (p j)) ≤
      3 * M * (3/16 - optimalRatio M M M) := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    have hprev := ih (fun i hi => hb i (by omega))
    have hx := hb j (by omega)
    have hx₀ : 0 < (p j : ℝ) := by exact_mod_cast (hp.valid j).1
    have hx' : (p j : ℝ) ≤ M := by exact_mod_cast hx
    have hs := edge_bound (M+j) hx (hp.valid j) (hp.valid (j+1)) (hp.edge j)
    rw [← Nat.add_assoc, Nat.cast_succ]
    by_cases hd : 3/16 - optimalRatio M (M+j+1) (p (j+1)) ≤ 0
    · have hv : Valid M := h₀ ▸ hp.valid 0
      have ht := sub_nonneg.mpr (optimal_lt_threshold M M hM hv).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (mul_nonneg (by positivity) ht)
    · have hm : 3/16 - optimalRatio M (M+j+1) (p (j+1)) ≤
          3/16 - optimalRatio M (M+j) (p j) := by
        apply le_of_mul_le_mul_left _ hx₀
        linarith only [hs, hd]
      have hh : 3 * (p j : ℝ) ≤ 3 * M + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      linarith only [hs, hprev, mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hm)]

private theorem long_return {M : ℕ} (hc : CycleMaximum M) :
    ∃ (p : ℕ → ℕ) (j : ℕ), UnitPath p ∧ p 0 = M ∧ p j = M ∧
      M ≤ 2*j ∧ j ≤ M ∧ ∀ i ≤ j, p i ≤ M := by
  obtain ⟨p, n, hp, h₀, hn, hn₀, hnM, hb⟩ := hc
  have hper (i : ℕ) : p (n+i) = p i := by
    simpa using shifted_eq hp (hn.trans h₀.symm) i
  have hmul (k : ℕ) : p (n*k) = M := by
    induction k with
    | zero => simpa using h₀
    | succ k ih => rw [Nat.mul_succ, Nat.add_comm, hper, ih]
  have hb' (i : ℕ) : p i ≤ M := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i ≤ n
      · exact hb _ hi
      · exact (show p i = p (i-n) by
          simpa only [Nat.add_sub_of_le (show n ≤ i by omega)] using hper (i-n)).trans_le
            (ih (i-n) (by omega))
  refine ⟨p, n*(M/n), hp, h₀, hmul _, ?_, Nat.mul_div_le M n, fun i _ => hb' i⟩
  have hm := Nat.mod_add_div M n
  have hlt := Nat.mod_lt M hn₀
  have hge := Nat.le_mul_of_pos_right n (Nat.div_pos hnM hn₀)
  omega

/-- A cycle maximum loses at least a seventh of its remaining distance
to the threshold when the allowed depth doubles. -/
theorem cycle_deficit {M : ℕ} (hM : 7 ≤ M) (hv : Valid M) (hc : CycleMaximum M) :
    3/16 - optimalRatio M (2*M) M ≤ (6/7) * (3/16 - optimalRatio M M M) := by
  obtain ⟨p, j, hp, h₀, hj, hhalf, hle, hb⟩ := long_return hc
  have h := path_deficit hM hp h₀ j hb
  rw [hj] at h
  have hh : (M : ℝ) ≤ 2*j := by exact_mod_cast hhalf
  have hm : 0 < (M : ℝ) := by exact_mod_cast hv.1
  have hd := sub_nonneg.mpr (optimal_lt_threshold M (2*M) hM hv).le
  have hi : optimalRatio M (M+j) M ≤ optimalRatio M (2*M) M :=
    optimal_mono _ _ (show M+j ≤ 2*M by omega)
  apply le_of_mul_le_mul_left _ hm
  linarith only [h, mul_le_mul_of_nonneg_right hh hd,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 3 * (M : ℝ) + j by positivity)]

/-- A strict increase detects exactly the maxima of nontrivial cycles. -/
theorem cycle_maximum_iff {M : ℕ} (hM : 7 ≤ M) (hv : Valid M) :
    CycleMaximum M ↔ optimalRatio M M M < optimalRatio M (2*M) M := by
  constructor
  · intro h
    linarith only [cycle_deficit hM hv h, optimal_lt_threshold M M hM hv]
  · intro h
    by_contra hc
    rw [two_mul, optimal_stable hv hc] at h
    exact lt_irrefl _ h

/-- The ratio stabilizes exactly when M is not a cycle maximum. -/
theorem stable_maximum_iff {M : ℕ} (hM : 7 ≤ M) (hv : Valid M) :
    optimalRatio M (2*M) M = optimalRatio M M M ↔ ¬ CycleMaximum M := by
  constructor
  · intro he hc
    exact ((cycle_maximum_iff hM hv).mp hc).ne he.symm
  · intro h
    rw [two_mul, optimal_stable hv h]

/-- The fixed numerical threshold distinguishes a return from stability. -/
theorem cycle_threshold_iff {M : ℕ} (hM : 7 ≤ M) (hv : Valid M) :
    CycleMaximum M ↔
      3/16 - optimalRatio M (2*M) M ≤ (6/7) * (3/16 - optimalRatio M M M) := by
  refine ⟨cycle_deficit hM hv, ?_⟩
  intro h
  by_contra hn
  rw [(stable_maximum_iff hM hv).mpr hn] at h
  linarith only [optimal_lt_threshold M M hM hv, h]

private theorem no_cycle_of_conjecture (hc : Conjecture) {M : ℕ} (hM : 7 ≤ M) :
    ¬ CycleMaximum M := by
  rintro ⟨p, j, hp, h₀, hj, hj₀, _, _⟩
  have horbit (i : ℕ) : ∃ k : ℕ, i ≤ k ∧ shortcut^[k] M = p i := by
    induction i with
    | zero => exact ⟨0, le_rfl, h₀.symm⟩
    | succ i ih =>
      obtain ⟨k, hk, h⟩ := ih
      obtain ⟨a, ha, he⟩ := edge_precedes_pos (hp.valid i) (hp.edge i)
      exact ⟨a + k, by omega, by rw [Function.iterate_add_apply, h, he]⟩
  obtain ⟨k, hk, he⟩ := horbit j
  exact high_not_periodic hc (by omega : 2 < M) (by omega : 0 < k) (he.trans hj)

/-- This test has no initial verification parameter. The only odd units
below seven are 1 and 5, and both reach 1. -/
def StableMaxima : Prop :=
  ∀ M : ℕ, 7 ≤ M → Valid M → optimalRatio M (2*M) M = optimalRatio M M M

private theorem exclude_history (h : StableMaxima) {M j : ℕ} {p : ℕ → ℕ}
    (hp : UnitPath p) (hM : 7 ≤ M) (hj : M ≤ j) (hm : p j = M)
    (hb : ∀ i, j-M ≤ i → i ≤ j → p i ≤ M) : False := by
  have hv : Valid M := hm ▸ hp.valid j
  apply (stable_maximum_iff hM hv).mp (h _ hM hv)
  apply cycle_of_history
  refine ⟨fun i => p (j-M+i), ⟨fun i => hp.valid _, fun i => hp.edge _⟩, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel hj] using hm
  · exact fun i hi => hb _ (by omega) (by omega)

private theorem unbounded_of_stable (h : StableMaxima) {p : ℕ → ℕ}
    (hp : UnitPath p) (hl : ∀ i, 7 ≤ p i) (K j : ℕ) : ∃ i ≥ j, K ≤ p i := by
  induction K generalizing j with
  | zero => exact ⟨j, le_rfl, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨i, hi, hki⟩ := ih (j+K)
    by_contra! hsmall
    have : p i < K+1 := hsmall i (by omega)
    have he : p i = K := by omega
    exact exclude_history h hp (he ▸ hl i) (by omega) he
      (fun t hlo _ => Nat.le_of_lt_succ (hsmall t (by omega)))

/-- A finite equality at each M replaces the peak comparison and all
assumptions about a previously verified initial interval. -/
theorem conjecture_of_stability (h : StableMaxima) (hb : CandidateIntervalBound 0) :
    Conjecture := by
  classical
  intro n hn
  by_contra hf
  obtain ⟨p, hv, hfail, he⟩ := path_of_failure hn hf
  have hp : UnitPath p := ⟨hv, he⟩
  have hl (i : ℕ) : 7 ≤ p i := by
    have vi := hv i
    by_contra! hi
    apply hfail i
    rcases (show p i = 1 ∨ p i = 5 by unfold Valid at vi; omega) with hi' | hi'
    · rw [hi']; exact reaches_one
    · rw [hi']; exact (reaches_iff_shortcut 5).mpr ⟨4, by decide⟩
  let d := p 0 ^ 2 + p 0 + 22
  have hd : 0 < d := by unfold d; omega
  obtain ⟨R, _, hdR, htest⟩ := hb d hd
  have hit : ∃ i, R ≤ p i := by
    obtain ⟨i, _, hi⟩ := unbounded_of_stable h hp hl R 0
    exact ⟨i, hi⟩
  let j := Nat.find hit
  have hj : R ≤ p j := Nat.find_spec hit
  have hprev (i : ℕ) (hi : i < j) : p i < R := lt_of_not_ge (Nat.find_min hit hi)
  have hjpos : 0 < j := by
    by_contra! hz
    rw [show j = 0 by omega] at hj
    unfold d at hdR
    omega
  have hup : 2*p j ≤ 3*R := by
    have hg := edge_growth (he (j-1))
    rw [Nat.sub_add_cancel hjpos] at hg
    have := hprev (j-1) (by omega)
    omega
  have hbound (i : ℕ) (hi : i ≤ j) : p i ≤ p j := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hprev _ hlt).le.trans hj
  rcases le_total (p j) j with hlong | hshort
  · exact exclude_history h hp (hl j) hlong rfl (fun i _ hi => hbound i hi)
  · have hc := peakCandidate_of_path p hv he j hbound (Or.inr (by unfold d at hdR; omega))
    obtain ⟨P, ht⟩ := htest _ hj hup (hv j) hc
    have hlow := P.short_path hshort p hv he hbound
    have hu : (0 : ℝ) < p 0 := by exact_mod_cast (hv 0).1
    have hd' : (p 0 : ℝ) + 22 ≤ d := by
      exact_mod_cast (show p 0 + 22 ≤ d by unfold d; omega)
    apply ht.not_ge
    apply le_trans _ hlow
    apply le_min
    · exact one_div_le_one_div_of_le hu (by linarith)
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr
      linarith

theorem no_base_criterion_iff : (StableMaxima ∧ CandidateIntervalBound 0) ↔ Conjecture := by
  constructor
  · exact fun h => conjecture_of_stability h.1 h.2
  · intro hc
    constructor
    · exact fun _ hM hv => (stable_maximum_iff hM hv).mpr (no_cycle_of_conjecture hc hM)
    · intro d hd
      obtain ⟨R, hR, hdR, ht⟩ := intervalBound_of_conjecture hc 0 d hd
      exact ⟨R, hR, hdR, fun M hlo hhi hv _ => ht M hlo hhi hv⟩

end Collatz.Trace
