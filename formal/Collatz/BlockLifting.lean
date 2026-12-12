import Collatz.Block

/-!
# Block evolution on a uniform binary period

A common suffix supplies all fresh digits to a family. For a single
pair this recovers the mean used in the fair pair estimate. For a block
starting at one, its 2^N possible suffixes give the positive representatives
1 through 2^N, including the zero residue at the right endpoint.
-/

namespace Collatz.Block

open Finset

/-- Indicator that the two points still differ in state or count. -/
noncomputable def apart (u v : Point) : ℝ := if u = v then 0 else 1

/-- Probability that a shared sequence of n bits leaves two points apart. -/
noncomputable def apartMean (n : ℕ) (u v : Point) : ℝ :=
  fair (fun p : Point × Point => fun b => (next p.1 b, next p.2 b))
    n (fun p => apart p.1 p.2) (u, v)

@[simp] theorem apartMean_zero (u v : Point) : apartMean 0 u v = apart u v := rfl

theorem apartMean_succ (n : ℕ) (u v : Point) :
    apartMean (n + 1) u v =
      (apartMean n (next u false) (next v false) +
        apartMean n (next u true) (next v true)) / 2 := rfl

/-- The point obtained after n steps using the suffix t. -/
def liftPoint (n t : ℕ) (u : Point) : Point :=
  let x := u.2 + 3 ^ u.1 * t
  (u.1 + oddInputs n x, shortcut^[n] x)

def liftFamily (n t : ℕ) (S : Family) : Family := S.image (liftPoint n t)

@[simp] theorem liftPoint_zero (u : Point) : liftPoint 0 0 u = u := by
  simp [liftPoint, oddInputs]

/-- Splitting off the lowest bit agrees with the one-step update. -/
theorem liftPoint_succ (n t : ℕ) (u : Point) (b : Bool) :
    liftPoint (n + 1) (2 * t + b.toNat) u = liftPoint n t (next u b) := by
  have he : u.2 + 3 ^ u.1 * (2 * t + b.toNat) =
      u.2 + 3 ^ u.1 * b.toNat + 2 * (3 ^ u.1 * t) := by ring
  simp only [liftPoint, next, he, oddInputs, Function.iterate_succ_apply,
    shortcut_add_two_mul, Nat.add_mul_mod_self_left]
  rw [pow_add, mul_assoc, mul_left_comm (3 ^ u.1)]
  exact Prod.ext (by simp only; omega) rfl

@[simp] theorem liftFamily_zero (S : Family) : liftFamily 0 0 S = S := by
  ext u
  simp [liftFamily]

theorem liftFamily_succ (n t : ℕ) (S : Family) (b : Bool) :
    liftFamily (n + 1) (2 * t + b.toNat) S = liftFamily n t (advance S b) := by
  unfold liftFamily advance
  rw [image_image]
  congr 1
  funext u
  exact liftPoint_succ n t u b

private theorem split_period (f : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ range (2 * m), f t =
      (∑ t ∈ range m, f (2 * t)) + ∑ t ∈ range m, f (2 * t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

/-- Enumerate a finite fair tree using integers with the first bit lowest. -/
private theorem fair_period {S : Type*} (T : S → Bool → S) (lift : ℕ → ℕ → S → S)
    (h₀ : ∀ u, lift 0 0 u = u)
    (hs : ∀ n t u (b : Bool), lift (n + 1) (2 * t + b.toNat) u = lift n t (T u b))
    (n : ℕ) (f : S → ℝ) (u : S) :
    fair T n f u = (∑ t ∈ range (2 ^ n), f (lift n t u)) / (2 : ℝ) ^ n := by
  induction n generalizing u with
  | zero => simp [h₀]
  | succ n ih =>
    have he (t : ℕ) : lift (n + 1) (2 * t) u = lift n t (T u false) :=
      hs n t u false
    have ho (t : ℕ) : lift (n + 1) (2 * t + 1) u = lift n t (T u true) :=
      hs n t u true
    rw [fair_succ, ih, ih, pow_succ' (2 : ℕ), split_period]
    simp only [he, ho]
    rw [← add_div, div_div, pow_succ]

theorem fair_advance_eq_sum (n : ℕ) (f : Family → ℝ) (S : Family) :
    fair advance n f S =
      (∑ t ∈ range (2 ^ n), f (liftFamily n t S)) / (2 : ℝ) ^ n :=
  fair_period advance liftFamily liftFamily_zero liftFamily_succ n f S

theorem apartMean_eq_meanUnmerged (n : ℕ) (u v : Point) :
    apartMean n u v = Pair.meanUnmerged n u.1 v.1 u.2 v.2 := by
  let lift (l t : ℕ) (p : Point × Point) := (liftPoint l t p.1, liftPoint l t p.2)
  unfold apartMean Pair.meanUnmerged
  rw [fair_period _ lift (by simp [lift]) (by simp [lift, liftPoint_succ])]
  simp only [lift, apart, liftPoint, Pair.unmerged, Prod.mk.injEq]

/-- The suffix adds t to every member of the original block. -/
theorem liftFamily_initial (n t D r : ℕ) :
    liftFamily n t (initial D r) = (range D).image
      (fun i => (oddInputs n (r + t + i), shortcut^[n] (r + t + i))) := by
  unfold liftFamily initial
  rw [image_image]
  congr 1
  funext i
  simp only [Function.comp_apply, liftPoint, pow_zero, one_mul, zero_add]
  rw [Nat.add_right_comm r i t]

/-- A block of width zero also satisfies both conditions, by vacuity. -/
theorem card_liftFamily_initial_le_one (n t D r : ℕ) :
    (liftFamily n t (initial D r)).card ≤ 1 ↔ BalancedMerger n D (r + t) := by
  rw [liftFamily_initial, card_le_one]
  constructor
  · intro h i hi
    have h₀ : 0 ∈ range D := mem_range.mpr (by omega)
    have he := h _ (mem_image_of_mem _ (mem_range.mpr hi)) _ (mem_image_of_mem _ h₀)
    exact Prod.mk.inj he
  · intro h u hu v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [(h i (mem_range.mp hi)).1, (h i (mem_range.mp hi)).2,
      (h j (mem_range.mp hj)).1, (h j (mem_range.mp hj)).2]

/-- Exact number of balanced mergers among the positive representatives
1 through 2^N. There is one representative for each binary suffix. -/
theorem fair_fused_initial_mul (N D : ℕ) :
    fair advance N fused (initial D 1) * (2 : ℝ) ^ N =
      (count (BalancedMerger N D) (2 ^ N) : ℝ) := by
  classical
  rw [fair_advance_eq_sum, div_mul_cancel₀ _ (by positivity)]
  simp only [fused, card_liftFamily_initial_le_one, sum_boole]
  apply congrArg Nat.cast
  apply card_bij (fun t _ => 1 + t)
  · intro t ht
    obtain ⟨ht, hf⟩ := mem_filter.mp ht
    have := mem_range.mp ht
    exact mem_anchors.mpr ⟨by omega, by omega, hf⟩
  · intro t _ j _ he
    omega
  · intro a ha
    obtain ⟨ha₁, ha₂, hm⟩ := mem_anchors.mp ha
    have he : 1 + (a - 1) = a := by omega
    refine ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩
    rw [he]
    exact hm

/-! ## Expected absolute difference of the two accumulated counts -/

noncomputable def gapMean (n : ℕ) (u v : Point) : ℝ :=
  fair (fun p : Point × Point => fun b => (next p.1 b, next p.2 b))
    n (fun p => |(p.1.1 : ℝ) - p.2.1|) (u, v)

@[simp] theorem gapMean_zero (u v : Point) :
    gapMean 0 u v = |(u.1 : ℝ) - v.1| := rfl

theorem gapMean_succ (n : ℕ) (u v : Point) :
    gapMean (n + 1) u v =
      (gapMean n (next u false) (next v false) +
        gapMean n (next u true) (next v true)) / 2 := rfl

theorem gapMean_swap (n : ℕ) (u v : Point) : gapMean n u v = gapMean n v u := by
  induction n generalizing u v with
  | zero => exact abs_sub_comm _ _
  | succ n ih =>
    rw [gapMean_succ, gapMean_succ, ih (next u false), ih (next u true)]

open Pair

private theorem gapMean_raw (n p k a b : ℕ) :
    gapMean n (p, a) (p + k, b) =
      fair step n (fun w => (w.1 : ℝ)) (raw k a b) := by
  induction n generalizing p k a b with
  | zero =>
    simp only [gapMean_zero, Nat.cast_add, fair_zero, raw]
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  | succ n ih =>
    have hafter (p k a b : ℕ) :
        gapMean n (p + a % 2, shortcut a) (p + k + b % 2, shortcut b) =
          fair step n (fun w => (w.1 : ℝ)) (step (raw k a b) (decide (a % 2 = 1))) := by
      rw [step_raw]
      split
      · have he : p + k + b % 2 = p + a % 2 + (k + b % 2 - a % 2) := by omega
        rw [he, ih]
      · have he : p + a % 2 = p + k + b % 2 + (a % 2 - (k + b % 2)) := by omega
        rw [gapMean_swap, he, ih]
    rw [gapMean_succ, fair_succ]
    simp only [next, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero]
    rw [hafter, hafter, raw_lift]
    have ho : (a + 3 ^ p) % 2 = (a % 2 + 1) % 2 := by
      rw [Nat.add_mod, three_odd]
    rw [ho]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha, add_comm]

/-- Ordered initial counts give the canonical state of the fair pair process. -/
theorem gapMean_eq_fair (n : ℕ) (t s : Point) (h : t.1 ≤ s.1) :
    gapMean n t s = fair Pair.step n (fun w => (w.1 : ℝ))
      (s.1 - t.1, (s.2 : ℤ) - 3 ^ (s.1 - t.1) * t.2) := by
  simpa only [Nat.add_sub_of_le h, Prod.mk.eta, raw] using
    gapMean_raw n t.1 (s.1 - t.1) t.2 s.2

end Collatz.Block
