import Collatz.TraceCycles
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Sqrt

/-!
# Trace tests using bounded shortcut images

For any length schedule the depth is bounded by both the ceiling and the
sum of that length and the number of distinct images of the interval.
The target count uses the same finite image plus short paths from
starts below the square root of the upper end of the octave.
-/

namespace Collatz.Trace

open Finset

/-- Distinct images of all positive starts through M. -/
def imageSet (t M : ℕ) : Finset ℕ :=
  (Icc 1 M).image (shortcut^[t])

/-- Effective depth bound obtained by counting ends of paths. -/
def compressedDepth (t M : ℕ) : ℕ :=
  min M (t + (imageSet t M).card)

theorem compressedDepth_le (t M : ℕ) : compressedDepth t M ≤ M :=
  min_le_left _ _

theorem compressedDepth_le_image (t M : ℕ) :
    compressedDepth t M ≤ t + (imageSet t M).card :=
  min_le_right _ _

/-- A shortcut segment ending at the target and never above twice the target. -/
def BoundedArrival (M j x : ℕ) : Prop :=
  0 < x ∧ shortcut^[j] x = M ∧ ∀ i ≤ j, shortcut^[i] x ≤ 2*M

/-- The two allowed types of witnesses for a terminal value. -/
def Retained (L : ℕ → ℕ) (M : ℕ) : Prop :=
  (∃ x, BoundedArrival M (L M.log2) x) ∨
  ∃ u j, u^2 ≤ M ∧ 3*M.log2/2 ≤ j ∧ j < L M.log2 ∧ BoundedArrival M j u

instance (M j x : ℕ) : Decidable (BoundedArrival M j x) := by
  unfold BoundedArrival
  infer_instance

instance (L : ℕ → ℕ) (M : ℕ) : Decidable (Retained L M) := by
  refine decidable_of_iff
    ((∃ x ≤ 2*M, BoundedArrival M (L M.log2) x) ∨
      ∃ u ≤ M.sqrt, ∃ j < L M.log2,
        3*M.log2/2 ≤ j ∧ BoundedArrival M j u) ?_
  constructor
  · rintro (⟨x, _, h⟩ | ⟨u, hu, j, hj, hl, h⟩)
    · exact Or.inl ⟨x, h⟩
    · exact Or.inr ⟨u, j, Nat.le_sqrt'.mp hu, hl, hj, h⟩
  · rintro (⟨x, h⟩ | ⟨u, j, hu, hl, hj, h⟩)
    · exact Or.inl ⟨x, h.2.2 0 (Nat.zero_le _), h⟩
    · exact Or.inr ⟨u, Nat.le_sqrt'.mpr hu, j, hj, hl, h⟩

/-- Taking the last a steps preserves the ceiling. -/
theorem BoundedArrival.suffix {M a b x : ℕ} (h : BoundedArrival M b x)
    (hab : a ≤ b) : ∃ y, BoundedArrival M a y := by
  refine ⟨shortcut^[b-a] x, ?_, ?_, ?_⟩
  · have h₀ (i : ℕ) : 0 < shortcut^[i] x := by
      induction i with
      | zero => exact h.1
      | succ i ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
    exact h₀ _
  · rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab, h.2.1]
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact h.2.2 _ (by omega)

/-- A sufficiently long schedule refines the test at 3k/2 steps. -/
theorem Retained.arrival {L : ℕ → ℕ} {M : ℕ} (h : Retained L M)
    (hL : 3*M.log2/2 ≤ L M.log2) : ∃ x, BoundedArrival M (3*M.log2/2) x := by
  rcases h with ⟨x, hx⟩ | ⟨u, j, _, hj, _, hu⟩
  · exact hx.suffix hL
  · exact hu.suffix hj

/-- In particular the new test refines the original k-step filter. -/
theorem Retained.peakCandidate {L : ℕ → ℕ} {M : ℕ} (h : Retained L M)
    (hL : M.log2 ≤ L M.log2) : PeakCandidate M := by
  have h' : ∃ x, BoundedArrival M M.log2 x := by
    rcases h with ⟨x, hx⟩ | ⟨u, j, _, hj, _, hu⟩
    · exact hx.suffix hL
    · exact hu.suffix (by omega)
  obtain ⟨x, hx, he, hb⟩ := h'
  exact ⟨x, hx, hb 0 (Nat.zero_le _), he⟩

/-- List of retained values in one octave, before restriction to valid units. -/
def retainedValues (L : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Ico (2^k) (2^(k+1))).filter (Retained L)

theorem mem_retainedValues {L : ℕ → ℕ} {k M : ℕ} :
    M ∈ retainedValues L k ↔ (2^k ≤ M ∧ M < 2^(k+1)) ∧ Retained L M := by
  simp only [retainedValues, mem_filter, mem_Ico]

theorem retainedValues_card (L : ℕ → ℕ) (k : ℕ) :
    (retainedValues L k).card ≤
      (imageSet (L k) (2^(k+2))).card + L k * Nat.sqrt (2^(k+1)) := by
  let s := range (L k) ×ˢ Icc 1 (Nat.sqrt (2^(k+1)))
  let f := fun p : ℕ × ℕ => shortcut^[p.1] p.2
  have sub : retainedValues L k ⊆ imageSet (L k) (2^(k+2)) ∪ s.image f := by
    intro M hM
    obtain ⟨⟨hl, hu⟩, h⟩ := mem_retainedValues.mp hM
    have hpos : 0 < M := lt_of_lt_of_le (by positivity) hl
    have hk := (Nat.log2_eq_iff hpos.ne').mpr ⟨hl, hu⟩
    unfold Retained at h
    rw [hk] at h
    rcases h with ⟨x, hx, he, hb⟩ | ⟨u, j, hsq, _, hj, hx, he, _⟩
    · apply mem_union_left
      refine mem_image.mpr ⟨x, mem_Icc.mpr ⟨hx, ?_⟩, he⟩
      have h0 : x ≤ 2*M := hb 0 (by omega)
      rw [pow_succ]
      omega
    · apply mem_union_right
      have hs := Nat.le_sqrt'.mpr (hsq.trans hu.le)
      exact mem_image.mpr ⟨(j,u), mem_product.mpr
        ⟨mem_range.mpr hj, mem_Icc.mpr ⟨hx,hs⟩⟩, he⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_image_le.trans (by simp [s])

private theorem pow_two_prefix (x m : ℕ) :
    shortcut^[m] (2^m*x) = x ∧
      ∀ i < m, shortcut^[i] (2^m*x) ≤ 2^m*x ∧ shortcut^[i] (2^m*x) % 2 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, shortcut_even]
    refine ⟨ih.1, ?_⟩
    rintro (_|i) hi
    · simp
    · rw [Function.iterate_succ_apply, shortcut_even]
      obtain ⟨hle, he⟩ := ih.2 i (by omega)
      exact ⟨by omega, he⟩

private theorem edge_segment {x y M : ℕ} (vx : Valid x)
    (ex : Edge x y) (hx : x ≤ M) :
    ∃ a : ℕ, 0 < a ∧ shortcut^[a] x = y ∧
      ∀ i < a, shortcut^[i] x ≤ 2*M ∧ (shortcut^[i] x % 2 = 1 → shortcut^[i] x = x) := by
  obtain ⟨_|a, ha, he⟩ := ex
  · omega
  rw [pow_succ', mul_assoc] at he
  have hs : shortcut x = 2^a*y := by simp [shortcut, vx.2.1, he]
  have ht := pow_two_prefix y a
  refine ⟨a+1, ha, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hs, ht.1]
  · rintro (_|i) hi
    · simp only [Function.iterate_zero_apply]
      exact ⟨by omega, by simp⟩
    · rw [Function.iterate_succ_apply, hs]
      obtain ⟨hle, hv⟩ := ht.2 i (by omega)
      have := vx.1
      exact ⟨by omega, by omega⟩

/-- Read a bounded odd path as a shortcut path. Every earlier odd shortcut
state corresponds to a strictly earlier odd vertex. -/
private theorem shortcut_segment {p : ℕ → ℕ} (hp : UnitPath p) (j : ℕ)
    {M : ℕ} (hb : ∀ i ≤ j, p i ≤ M) :
    ∃ n : ℕ, j ≤ n ∧ shortcut^[n] (p 0) = p j ∧
      (∀ i ≤ n, shortcut^[i] (p 0) ≤ 2*M) ∧
      ∀ i < n, shortcut^[i] (p 0) % 2 = 1 →
        ∃ a < j, p a = shortcut^[i] (p 0) := by
  induction j with
  | zero =>
    refine ⟨0, le_rfl, rfl, ?_, by simp⟩
    intro i hi
    have := hb 0 le_rfl
    rw [show i = 0 by omega, Function.iterate_zero_apply]
    omega
  | succ j ih =>
    obtain ⟨n, hn, he, hl, ho⟩ := ih (fun i hi => hb i (by omega))
    obtain ⟨t, ht, he', hstep⟩ := edge_segment (hp.valid j) (hp.edge j) (hb j (by omega))
    have endpt : shortcut^[t+n] (p 0) = p (j+1) := by
      rw [Function.iterate_add_apply, he, he']
    refine ⟨t+n, by omega, endpt, ?_, ?_⟩
    · intro i hi
      by_cases hi' : i ≤ n
      · exact hl i hi'
      rcases hi.eq_or_lt with h | h
      · rw [h, endpt]
        have := hb (j+1) le_rfl
        omega
      rw [← Nat.sub_add_cancel (show n ≤ i by omega), Function.iterate_add_apply, he]
      exact (hstep (i-n) (by omega)).1
    · intro i hi odd
      by_cases hi' : i < n
      · obtain ⟨a, ha, h⟩ := ho i hi' odd
        exact ⟨a, by omega, h⟩
      rw [← Nat.sub_add_cancel (show n ≤ i by omega), Function.iterate_add_apply, he] at odd ⊢
      exact ⟨j, Nat.lt_succ_self _, ((hstep (i-n) (by omega)).2 odd).symm⟩

private theorem tail_unit {p : ℕ → ℕ} (hp : UnitPath p) (i : ℕ) :
    UnitPath (fun n => p (i+n)) :=
  ⟨fun _ => hp.valid _, fun _ => hp.edge _⟩

private theorem earlier_hit {p : ℕ → ℕ} (hp : UnitPath p) {M n : ℕ}
    (hb : ∀ i ≤ n, p i ≤ M) {i j t : ℕ} (hij : i < j) (hj : j+t ≤ n)
    (he : shortcut^[t] (p i) = shortcut^[t] (p j)) :
    ∃ a < n, p a = p n := by
  obtain ⟨b, hbl, hbe, _, hbo⟩ := shortcut_segment (tail_unit hp j) (n-j)
    (M := M) (fun k hk => hb _ (by omega))
  obtain ⟨c, hcl, hce, _, hco⟩ := shortcut_segment (tail_unit hp i) (j-i)
    (M := M) (fun k hk => hb _ (by omega))
  simp only [Nat.add_zero, Nat.add_sub_of_le (show j ≤ n by omega)] at hbe hbo
  simp only [Nat.add_zero, Nat.add_sub_of_le hij.le] at hce hco
  have eq : shortcut^[b] (p i) = p n := by
    rw [← Nat.sub_add_cancel (show t ≤ b by omega), Function.iterate_add_apply, he,
      ← Function.iterate_add_apply, Nat.sub_add_cancel (show t ≤ b by omega), hbe]
  by_cases h : b < c
  · obtain ⟨a, ha, hae⟩ := hco b h (by rw [eq]; exact (hp.valid n).2.1)
    exact ⟨i+a, by omega, hae.trans eq⟩
  · rw [← Nat.sub_add_cancel (show c ≤ b by omega), Function.iterate_add_apply, hce] at eq
    obtain ⟨a, ha, hae⟩ := hbo (b-c) (by omega) (by rw [eq]; exact (hp.valid n).2.1)
    exact ⟨j+a, by omega, hae.trans eq⟩

private theorem repeat_at_depth {p : ℕ → ℕ} (hp : UnitPath p) (t M : ℕ)
    (hb : ∀ i ≤ compressedDepth t M, p i ≤ M) :
    ∃ a < compressedDepth t M, p a = p (compressedDepth t M) := by
  let n := compressedDepth t M
  have pigeon (j : ℕ) (A : Finset ℕ) (hc : A.card + j ≤ n)
      (ha : ∀ i ≤ n-j, shortcut^[j] (p i) ∈ A) : ∃ a < n, p a = p n := by
    have hcard : A.card < (range (n-j+1)).card := by rw [card_range]; omega
    obtain ⟨i, hi, l, hl, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (f := fun i => shortcut^[j] (p i)) hcard
      (fun i h => ha i (Nat.lt_succ_iff.mp (mem_range.mp h)))
    rw [mem_range] at hi hl
    rcases lt_or_gt_of_ne hne with h | h
    · exact earlier_hit hp hb h (by omega) he
    · exact earlier_hit hp hb h (by omega) he.symm
  change ∃ a < n, p a = p n
  by_cases h : M ≤ t + (imageSet t M).card
  · apply pigeon 0 (Icc 1 M) (by simp [n, compressedDepth, h])
    exact fun i hi => mem_Icc.mpr ⟨(hp.valid i).1, hb _ hi⟩
  · have h₁ : n = t + (imageSet t M).card := min_eq_right (by omega)
    apply pigeon t (imageSet t M) (by omega)
    intro i hi
    exact mem_image.mpr ⟨p i, mem_Icc.mpr ⟨(hp.valid i).1, hb i (by change i ≤ n; omega)⟩, rfl⟩

-- Local forms of the private path lemmas from TraceCycles.
private def BoundedPath (M n y : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, UnitPath p ∧ p n = y ∧ ∀ i ≤ n, p i ≤ M

private theorem successor_unique {x y z : ℕ} (vy : Valid y) (vz : Valid z)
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

private theorem same_tail {p : ℕ → ℕ} (hp : UnitPath p) {i j : ℕ}
    (h : p i = p j) (d : ℕ) : p (i+d) = p (j+d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply successor_unique (hp.valid _) (hp.valid _) (hp.edge (i+d))
    rw [ih]
    exact hp.edge _

private theorem bounded_path_zero {M y : ℕ} (hy : y ≤ M) (vy : Valid y) : BoundedPath M 0 y := by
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

private theorem bounded_path_succ {M n x y : ℕ} (h : BoundedPath M n x) (he : Edge x y)
    (hy : y ≤ M) (vy : Valid y) : BoundedPath M (n+1) y := by
  obtain ⟨p, hp, rfl, hb⟩ := h
  have hj := successor_unique (hp.valid (n+1)) vy (hp.edge n) he
  refine ⟨p, hp, hj, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | hl
  · rwa [hj]
  · exact hb i (by omega)

/-- Leaving room for longer paths has no effect if there is no history
of length n under the ceiling. -/
private theorem stable_without_bounded_path {M y : ℕ} (n t : ℕ) (hy : y ≤ M) (vy : Valid y)
    (hh : ¬ BoundedPath M n y) : optimalRatio M (n+t) y = optimalRatio M n y := by
  induction n generalizing y with
  | zero => exact (hh (bounded_path_zero hy vy)).elim
  | succ n ih =>
    rw [Nat.succ_add, optimalRatio, optimalRatio]
    apply sup'_congr _ rfl
    intro x hx
    rcases (mem_options vy).mp hx with rfl | ⟨hb, vx, he⟩
    · simp [optionRatio]
    · have hs := ih hb vx (fun h => hh (bounded_path_succ h he hy vy))
      simp only [optionRatio, hs]

private theorem short_return {t M : ℕ} (h : BoundedPath M (compressedDepth t M) M) :
    ∃ (p : ℕ → ℕ) (j : ℕ), UnitPath p ∧ p 0 = M ∧ p j = M ∧
      0 < j ∧ j ≤ compressedDepth t M ∧ ∀ i ≤ j, p i ≤ M := by
  obtain ⟨p, hp, he, hb⟩ := h
  obtain ⟨i, hi, hiM⟩ := repeat_at_depth hp t M hb
  refine ⟨fun j => p (i+j), compressedDepth t M-i, tail_unit hp i, hiM.trans he,
    ?_, by omega, by omega, fun j hj => hb _ (by omega)⟩
  simp only [Nat.add_sub_of_le hi.le, he]

private theorem cycle_from_bounded {t M : ℕ} (h : BoundedPath M (compressedDepth t M) M) :
    CycleMaximum M := by
  obtain ⟨p, j, hp, he, hj, hjp, hjb, hb⟩ := short_return h
  exact ⟨p, j, hp, he, hj, hjp, hjb.trans (compressedDepth_le t M), hb⟩

private theorem bounded_of_cycle {M : ℕ} (h : CycleMaximum M) (d : ℕ) :
    BoundedPath M d M := by
  obtain ⟨p, n, hp, h₀, hn, hn₀, _, hb⟩ := h
  have hper (i : ℕ) : p (n+i) = p i := by
    simpa using same_tail hp (hn.trans h₀.symm) i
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
  refine ⟨fun j => p (n*d-d+j), tail_unit hp _, ?_, fun _ _ => hb' _⟩
  simp only [Nat.sub_add_cancel (Nat.le_mul_of_pos_left d hn₀), hmul]

/-- All greater depths agree, unless a path can return to the ceiling. -/
theorem compressed_eq_full (t : ℕ) {M : ℕ} (hv : Valid M) (h : ¬ CycleMaximum M) :
    optimalRatio M (compressedDepth t M) M = optimalRatio M M M := by
  have hno : ¬ BoundedPath M (compressedDepth t M) M := fun v => h (cycle_from_bounded v)
  have hs := stable_without_bounded_path _ (M-compressedDepth t M) le_rfl hv hno
  rw [Nat.add_sub_of_le (compressedDepth_le t M)] at hs
  exact hs.symm

private theorem raised_by_edge {M x y t : ℕ} {r : ℝ}
    (hr : r < 3/16) (hx : x ≤ M) (vx : Valid x) (vy : Valid y)
    (he : Edge x y) (h : r ≤ optimalRatio M t x) :
    r < optimalRatio M (t+1) y := by
  rw [optimalRatio]
  apply lt_of_lt_of_le _ (le_sup' (optionRatio y (optimalRatio M t))
    ((mem_options (M := M) vy).mpr (Or.inr ⟨hx, vx, he⟩)))
  rw [optionRatio, ite_eq_right vx.1.ne', lt_div_iff₀ (by positivity)]
  linarith only [hr, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x)]

private theorem raised_by_return {M d : ℕ} {p : ℕ → ℕ} (hM : 7 ≤ M)
    (hp : UnitPath p) (he : p 0 = M) (j : ℕ) (hj : 0 < j) (hb : ∀ i ≤ j, p i ≤ M) :
    optimalRatio M d M < optimalRatio M (d+j) (p j) := by
  have hv : Valid M := he ▸ hp.valid 0
  have hr := optimal_lt_threshold M d hM hv
  induction j with
  | zero => omega
  | succ j ih =>
    rw [← Nat.add_assoc]
    apply raised_by_edge hr (hb j (by omega)) (hp.valid j) (hp.valid _) (hp.edge j)
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, he, Nat.add_zero]
    · exact (ih h (fun i hi => hb i (by omega))).le

/-- Exact cycle test with depth computed from the measured image. -/
theorem compressed_stable_iff (t : ℕ) {M : ℕ} (hM : 7 ≤ M) (hv : Valid M) :
    optimalRatio M (2*compressedDepth t M) M =
      optimalRatio M (compressedDepth t M) M ↔ ¬ CycleMaximum M := by
  constructor
  · intro hs hc
    obtain ⟨p, j, hp, he, hj, hjp, hjb, hb⟩ := short_return (bounded_of_cycle hc (compressedDepth t M))
    have h := raised_by_return (d := compressedDepth t M) hM hp he j hjp hb
    rw [hj] at h
    have ht := optimal_mono M M
      (show compressedDepth t M+j ≤ 2*compressedDepth t M by omega)
    exact (h.trans_le ht).ne hs.symm
  · intro hn
    rw [two_mul]
    exact stable_without_bounded_path _ _ le_rfl hv (fun h => hn (cycle_from_bounded h))

/-- Arbitrarily long closed histories witness the first retention case. -/
theorem retained_of_cycle (L : ℕ → ℕ) {M : ℕ} (h : CycleMaximum M) :
    Retained L M := by
  let t := L M.log2
  obtain ⟨p, hp, he, hb⟩ := bounded_of_cycle h t
  obtain ⟨n, hn, hne, hnb, _⟩ := shortcut_segment hp t hb
  have h' : BoundedArrival M n (p 0) := ⟨(hp.valid 0).1, hne.trans he, hnb⟩
  exact Or.inl (h'.suffix hn)

private theorem arrival_growth (u j : ℕ) :
    2^j * (shortcut^[j] u + 1) ≤ 3^j * (u+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step (x : ℕ) : 2*(shortcut x+1) ≤ 3*(x+1) := by unfold shortcut; split <;> omega
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, pow_succ']
    exact (Nat.mul_le_mul_left _ (step _)).trans (by
      rw [mul_left_comm, mul_assoc]
      exact Nat.mul_le_mul_left 3 ih)

private theorem pow_separation (k : ℕ) :
    (6+k)*27^k ≤ 6*32^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith only [ih, Nat.zero_le (k*27^k), Nat.zero_le (27^k)]

private theorem required_length {M u j : ℕ} (hv : 0 < M)
    (hlarge : 6*(u+1)^2 ≤ M.log2) (he : shortcut^[j] u = M) :
    3*M.log2/2 ≤ j := by
  let k := M.log2
  have hk : 2^k ≤ M := Nat.log2_self_le hv.ne'
  have h := arrival_growth u j
  rw [he] at h
  by_contra! hs
  have hj : j*2 ≤ 3*k := by unfold k; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have h₁ : 32^k ≤ 27^k * (u+1)^2 := by
    calc
      32^k = 2^(3*k) * (2^k)^2 := by
        rw [← pow_mul 2 k 2, Nat.mul_comm k 2, pow_mul, pow_mul, ← mul_pow]; rfl
      _ ≤ 2^(3*k) * (M+1)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^d * (2^j * (M+1))^2 := by
        rw [hd, pow_add, pow_mul, mul_pow]
        ring
      _ ≤ 3^d * (3^j * (u+1))^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left h _)
      _ = 27^k * (u+1)^2 := by
        rw [show 27^k = 3^(3*k) by rw [pow_mul]; rfl, hd, pow_add, pow_mul, mul_pow]
        ring
  have h₂ := (pow_separation k).trans (Nat.mul_le_mul_left 6 h₁)
  rw [mul_left_comm, mul_comm (6+k)] at h₂
  have := Nat.le_of_mul_le_mul_left h₂ (by positivity)
  unfold k at this
  omega

theorem retained_of_record (L : ℕ → ℕ) {p : ℕ → ℕ} (hp : UnitPath p)
    (j : ℕ) (hb : ∀ i ≤ j, p i ≤ p j) (hsq : (p 0)^2 ≤ p j)
    (hlarge : 2^(6*(p 0+1)^2) ≤ p j) : Retained L (p j) := by
  obtain ⟨n, _, he, hnb, _⟩ := shortcut_segment hp j hb
  let t := L (p j).log2
  by_cases ht : t ≤ n
  · have h' : BoundedArrival (p j) n (p 0) := ⟨(hp.valid 0).1, he, hnb⟩
    exact Or.inl (h'.suffix ht)
  · have hv := (hp.valid j).1
    have hlen := required_length hv ((Nat.le_log2 hv.ne').mpr hlarge) he
    exact Or.inr ⟨p 0, n, hsq, hlen, lt_of_not_ge ht, (hp.valid 0).1, he, hnb⟩

/-- A finite comparison at each retained ceiling. -/
def CompressedStability (L : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 7 ≤ M → Valid M → Retained L M →
    let m := compressedDepth (L M.log2) M
    optimalRatio M (2*m) M = optimalRatio M m M

/-- Sparse interval tests use the same finite depth as the stability comparison. -/
def CompressedIntervals (L : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ R : ℕ, d ≤ R ∧
    ∀ M : ℕ, R ≤ M → 2*M ≤ 3*R → 7 ≤ M → Valid M → Retained L M →
      optimalRatio M (compressedDepth (L M.log2) M) M < 1/d

/-- Testing only retained ceilings still detects all cycle maxima. -/
theorem compressed_stability_equiv (L : ℕ → ℕ) :
    CompressedStability L ↔ StableMaxima := by
  constructor
  · intro h M hM hv
    apply (stable_maximum_iff hM hv).mpr
    intro hc
    have he := h M hM hv (retained_of_cycle L hc)
    exact (compressed_stable_iff (L M.log2) hM hv).mp he hc
  · intro h M hM hv _
    exact (compressed_stable_iff _ hM hv).mpr ((stable_maximum_iff hM hv).mp (h M hM hv))

private theorem impossible_history (h : StableMaxima) {M : ℕ} (hm : 7 ≤ M)
    (hv : Valid M) (hb : BoundedPath M M M) : False := by
  apply (stable_maximum_iff hm hv).mp (h M hm hv)
  apply cycle_from_bounded (t := M)
  simpa [compressedDepth] using hb

private theorem crosses (h : StableMaxima) {p : ℕ → ℕ} (hp : UnitPath p)
    (hl : ∀ i, 7 ≤ p i) (K j : ℕ) : ∃ i ≥ j, K ≤ p i := by
  induction K generalizing j with
  | zero => exact ⟨j, le_rfl, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨i, hi, hki⟩ := ih (j+K)
    by_contra! hsmall
    have : p i < K+1 := hsmall i (by omega)
    have he : p i = K := by omega
    apply impossible_history h (he ▸ hl i) (he ▸ hp.valid i)
    refine ⟨fun a => p (i-K+a), tail_unit hp _, ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel (show K ≤ i by omega)] using he
    · exact fun a _ => Nat.le_of_lt_succ (hsmall _ (by omega))

private theorem converge_of_compressed {L : ℕ → ℕ} (h : StableMaxima)
    (hb : CompressedIntervals L) : Conjecture := by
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
  let d := max (2^(6*(p 0+1)^2)) (p 0 ^ 2 + p 0 + 22)
  have h₁ : 2^(6*(p 0+1)^2) ≤ d := le_max_left _ _
  have h₂ : p 0 ^ 2 + p 0 + 22 ≤ d := le_max_right _ _
  have hd : 0 < d := by omega
  obtain ⟨R, hdR, htest⟩ := hb d hd
  have hit : ∃ i, R ≤ p i := by
    obtain ⟨i, _, hi⟩ := crosses h hp hl R 0
    exact ⟨i, hi⟩
  let j := Nat.find hit
  have hj : R ≤ p j := Nat.find_spec hit
  have hprev (i : ℕ) (hi : i < j) : p i < R := lt_of_not_ge (Nat.find_min hit hi)
  have hjpos : 0 < j := by
    by_contra! hz
    rw [show j = 0 by omega] at hj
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
  have hshort : j ≤ p j := by
    by_contra! hh
    apply impossible_history h (hl j) (hv j)
    refine ⟨fun i => p (j-p j+i), tail_unit hp _, ?_, ?_⟩
    · simp only [Nat.sub_add_cancel hh.le]
    · exact fun i hi => hbound _ (by omega)
  have hc := retained_of_record L hp j hbound (by omega)
    (h₁.trans (hdR.trans hj))
  have ht := htest _ hj hup (hl j) (hv j) hc
  have hnc := (stable_maximum_iff (hl j) (hv j)).mp (h _ (hl j) (hv j))
  rw [compressed_eq_full _ (hv j) hnc, ← optimalTest_ratio _ le_rfl (hv j)] at ht
  have hlow := (optimalTest (p j)).short_path hshort p hv he hbound
  have hu : (0 : ℝ) < p 0 := by exact_mod_cast (hv 0).1
  have hd' : (p 0 : ℝ) + 22 ≤ d := by
    exact_mod_cast (show p 0 + 22 ≤ d by omega)
  apply ht.not_ge
  apply le_trans _ hlow
  apply le_min
  · exact one_div_le_one_div_of_le hu (by linarith)
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr
    linarith

/-- For every schedule of shortcut lengths, universal convergence is
equivalent to stability and sparse comparisons at the measured depths. -/
theorem compressed_criterion_iff (L : ℕ → ℕ) :
    (CompressedStability L ∧ CompressedIntervals L) ↔ Conjecture := by
  constructor
  · rintro ⟨h, hb⟩
    exact converge_of_compressed ((compressed_stability_equiv L).mp h) hb
  · intro hc
    refine ⟨(compressed_stability_equiv L).mpr (no_base_criterion_iff.mpr hc).1, ?_⟩
    intro d hd
    obtain ⟨R, _, hdR, ht⟩ := intervalBound_of_conjecture hc 0 d hd
    refine ⟨R, hdR, ?_⟩
    intro M hlo hhi _ hv _
    obtain ⟨P, hP⟩ := ht M hlo hhi hv
    apply lt_of_le_of_lt _ hP
    apply le_trans (optimal_mono M M (compressedDepth_le _ _))
    change optimalRatio M M M ≤ _
    rw [← optimalTest_ratio _ le_rfl hv]
    exact optimal_le P hv

end Collatz.Trace
