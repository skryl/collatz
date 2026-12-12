import Collatz.Reduction
import Collatz.PairBounds
import Collatz.PairLifting

/-!
# From short pair comparisons to uniform transfer on every binary prefix

An endpoint class has the form a + 3^g k. Compare its failure count with
all progressions s + 3^g k for 1 ≤ s ≤ 3^g. Their union is an initial
interval. We compare only complete binary periods, retaining at least half
of the original indices. All lower bounds use integer proportions.
-/

namespace Collatz

open Finset
open scoped Classical

namespace UniformTransfer

/-- Number of failures among the first L points of the indicated progression. -/
noncomputable def mass (g a L : ℕ) : ℕ :=
  ((range L).filter fun k => Fails (a + 3 ^ g * k)).card

private theorem mass_sum (g a L : ℕ) :
    mass g a L = ∑ k ∈ range L, if Fails (a + 3 ^ g * k) then 1 else 0 := by
  simp [mass, sum_boole]

private theorem mass_mono (g a : ℕ) {L M : ℕ} (h : L ≤ M) :
    mass g a L ≤ mass g a M :=
  card_le_card (filter_subset_filter _ (range_mono h))

private theorem mass_add (g a L M : ℕ) :
    mass g a (L + M) = mass g a L + mass g (a + 3 ^ g * L) M := by
  simp only [mass_sum, sum_range_add, Nat.mul_add, Nat.add_assoc]

private theorem sum_blocks (m L : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m * L), f i = ∑ k ∈ range L, ∑ j ∈ range m, f (m * k + j) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The progressions with initial terms 1 through 3^g partition the sample. -/
theorem count_eq_sum_mass (g L : ℕ) :
    count Fails (3 ^ g * L) = ∑ j ∈ range (3 ^ g), mass g (j + 1) L := by
  have h (X : ℕ) : count Fails X = ∑ i ∈ range X, if Fails (i + 1) then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    symm
    apply card_bij (fun i _ => i + 1)
    · intro i hi
      obtain ⟨hi, hf⟩ := mem_filter.mp hi
      exact mem_anchors.mpr ⟨Nat.succ_pos _, mem_range.mp hi, hf⟩
    · intro i _ j _ he
      omega
    · intro n hn
      obtain ⟨hl, hu, hf⟩ := mem_anchors.mp hn
      refine ⟨n - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      simpa only [Nat.sub_add_cancel hl] using hf
  rw [h, sum_blocks, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mass_sum]
  apply sum_congr rfl
  intro k _
  rw [show 3 ^ g * k + j + 1 = j + 1 + 3 ^ g * k by omega]

/-- Summing one-period comparisons is valid with the same offset, since
both initial points shift by the same amount from one period to the next. -/
private theorem compare_periods {d t g a b : ℕ}
    (h : ∀ z : ℕ, d * mass g (b + z) t ≤ d * mass g (a + z) t + t)
    (M : ℕ) :
    d * mass g b (t * M) ≤ d * mass g a (t * M) + t * M := by
  induction M with
  | zero => simp [mass]
  | succ M ih =>
    rw [Nat.mul_succ, mass_add, mass_add, Nat.mul_add, Nat.mul_add]
    have h' := h (3 ^ g * (t * M))
    omega

/-- If each comparison loses at most one part in 2d and the initial
interval has failure density at least 1/d, the selected progression
has density at least 1/(2d). -/
theorem mass_lower {d g a L : ℕ}
    (h : ∀ s : ℕ, 1 ≤ s → s ≤ 3 ^ g →
      2 * d * mass g s L ≤ 2 * d * mass g a L + L)
    (hd : 3 ^ g * L ≤ d * count Fails (3 ^ g * L)) :
    L ≤ 2 * d * mass g a L := by
  have hsum :
      2 * (3 ^ g * L) ≤ 3 ^ g * (2 * d * mass g a L + L) := by
    calc
      _ ≤ 2 * (d * count Fails (3 ^ g * L)) := Nat.mul_le_mul_left _ hd
      _ = ∑ j ∈ range (3 ^ g), 2 * d * mass g (j + 1) L := by
        rw [count_eq_sum_mass, ← Nat.mul_assoc, Finset.mul_sum]
      _ ≤ ∑ _j ∈ range (3 ^ g), (2 * d * mass g a L + L) :=
        sum_le_sum fun j hj => h (j + 1) (Nat.succ_pos _) (mem_range.mp hj)
      _ = _ := by simp
  rw [Nat.mul_left_comm] at hsum
  have hh := Nat.le_of_mul_le_mul_left hsum (by positivity)
  omega

private theorem prefix_bounds {N r : ℕ} (hr : r ≤ 2 ^ N) :
    shortcut^[N] r ≤ 2 ^ (2 * N) ∧ 3 ^ oddInputs N r ≤ 2 ^ (2 * N) := by
  have hg (k n : ℕ) : oddInputs k n ≤ k := by
    induction k generalizing n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [oddInputs]
      have := ih (shortcut n)
      omega
  have ht (k n : ℕ) : shortcut^[k] n ≤ 2 ^ k * n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h (m : ℕ) : shortcut m ≤ 2 * m := by
        unfold shortcut
        split <;> omega
      rw [Function.iterate_succ_apply', pow_succ', Nat.mul_assoc]
      exact (h _).trans (Nat.mul_le_mul_left _ ih)
  constructor
  · rw [two_mul, pow_add]
    exact (ht N r).trans (Nat.mul_le_mul_left _ hr)
  · rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (hg N r)).trans
      (Nat.pow_le_pow_left (by decide) _)

/-- The prefix fraction 1/(2K+1) leaves enough suffixes to include a
complete binary period of length 2^(K * (2N)). -/
private theorem period_fits (K X : ℕ) (hX : 0 < X) :
    let N := prefixLength (2 * K + 1) X
    2 ^ (K * (2 * N)) ≤ X / 2 ^ N := by
  intro N
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos N)).mpr
  rw [← pow_add]
  apply (Nat.le_log2 (Nat.ne_of_gt hX)).mp
  have h := Nat.div_mul_le_self X.log2 (2 * K + 1)
  change N * (2 * K + 1) ≤ X.log2 at h
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [show K * (2 * N) = N * (2 * K) by ac_rfl]
  exact h

private theorem truncate {L t : ℕ} (ht : 0 < t) (hL : t ≤ L) :
    t ≤ t * (L / t) ∧ t * (L / t) ≤ L ∧ L ≤ 2 * (t * (L / t)) := by
  have h := Nat.le_mul_of_pos_right t (Nat.div_pos hL ht)
  exact ⟨h, Nat.mul_div_le _ _, by
    have := Nat.div_add_mod L t
    have := Nat.mod_lt L ht
    omega⟩

private theorem ceil_fraction {L b : ℕ} (hL : 0 < L) (hb : 0 < b) (A : ℕ) :
    (L - 1) / b + 1 ≤ A ↔ L ≤ b * A := by
  change (L - 1) / b < A ↔ _
  rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm A b]
  omega

open Pair

/-- In one full binary period, a disagreement of the two failure
indicators requires that the paths did not merge. -/
theorem compare_one_period {d t g a b : ℕ}
    (h : (d : ℝ) * fair step t alive (0, (b : ℤ) - a) ≤ 1) :
    d * mass g b (2 ^ t) ≤ d * mass g a (2 ^ t) + 2 ^ t := by
  let D (u : ℕ) := if Fails u then (1 : ℝ) else 0
  have hD (c : ℕ) : (mass g c (2 ^ t) : ℝ) =
      ∑ k ∈ range (2 ^ t), D (c + 3 ^ g * k) := by
    simp [D, mass, sum_boole]
  have hdiff (u v : ℕ) : D v ≤ D u + unmerged t g g u v := by
    unfold unmerged
    split
    · next he =>
      have hf : Fails u ↔ Fails v := by
        rw [← fails_shortcut_iterate t u, he.2, fails_shortcut_iterate]
      simp [D, hf]
    · unfold D
      split <;> split <;> norm_num
  have hm : (d : ℝ) * meanUnmerged t g g a b ≤ 1 := by
    change (d : ℝ) * meanUnmerged t g (g + 0) a b ≤ 1
    rw [meanUnmerged_eq_fair, pow_zero, one_mul]
    exact h
  unfold meanUnmerged at hm
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at hm
  have hh : (mass g b (2 ^ t) : ℝ) ≤ (mass g a (2 ^ t) : ℝ) +
      ∑ k ∈ range (2 ^ t), unmerged t g g (a + 3 ^ g * k) (b + 3 ^ g * k) := by
    rw [hD, hD, ← Finset.sum_add_distrib]
    exact sum_le_sum fun _ _ => hdiff _ _
  have hd := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)
  rw [mul_add] at hd
  exact_mod_cast hd.trans (add_le_add_right hm _)

/-- A lower density of 1/d on initial intervals transfers to every
progression of prefix endpoints at the cost of a factor four. -/
theorem prefix_lower {d N L K M r : ℕ}
    (hK : 0 < K)
    (hs : ∀ B : ℕ, 0 < B → ∀ c : ℤ, c.natAbs ≤ 2 ^ B →
      ((2 * d : ℕ) : ℝ) * fair step (K * B) alive (0, c) ≤ 1)
    (hd : ∀ X ≥ M, X ≤ d * count Fails X)
    (hN : M + 1 ≤ N) (hr : r ≤ 2 ^ N)
    (hL : 2 ^ (K * (2 * N)) ≤ L) :
    L ≤ 4 * d * (prefixFailures N r L).card := by
  let g := oddInputs N r
  let a := shortcut^[N] r
  let t := 2 ^ (K * (2 * N))
  let L' := t * (L / t)
  obtain ⟨ha, hg⟩ := prefix_bounds hr
  change a ≤ 2 ^ (2 * N) at ha
  change 3 ^ g ≤ 2 ^ (2 * N) at hg
  obtain ⟨ht, hle, hhalf⟩ := truncate (Nat.two_pow_pos _) hL
  have hthreshold : M ≤ 3 ^ g * L' := by
    calc
      M ≤ K * (2 * N) := by
        have h := Nat.le_mul_of_pos_left (2 * N) hK
        omega
      _ ≤ t := Nat.lt_two_pow_self.le
      _ ≤ L' := ht
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hl : L' ≤ 2 * d * mass g a L' := by
    apply mass_lower _ (hd _ hthreshold)
    intro s _ hsg
    apply compare_periods
    intro z
    apply compare_one_period
    apply hs (2 * N) (by omega)
    omega
  have hmass : mass g a L' ≤ (prefixFailures N r L).card :=
    mass_mono g a hle
  calc
    L ≤ 2 * L' := hhalf
    _ ≤ 2 * (2 * d * (prefixFailures N r L).card) :=
      Nat.mul_le_mul_left 2 (hl.trans (Nat.mul_le_mul_left _ hmass))
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]

end UniformTransfer

open UniformTransfer

/-- Uniform pair control on offsets with bounded binary length yields the
arithmetic transfer hypothesis of the conditional window reduction. -/
theorem uniformPrefixTransfer_of_smallOffsets (hs : Pair.SmallOffsets) :
    UniformPrefixTransfer := by
  rintro ⟨d, M, hd, hden⟩
  obtain ⟨K, hK, hfair⟩ := hs (2 * d) (by positivity)
  let q := 2 * K + 1
  refine ⟨q, 4 * d, 2 ^ ((M + 1) * q), by unfold q; omega, by positivity, ?_⟩
  intro X hX
  let N := prefixLength q X
  let L := X / 2 ^ N
  have hpos : 0 < X := lt_of_lt_of_le (Nat.two_pow_pos _) hX
  have hN : M + 1 ≤ N := by
    apply (Nat.le_div_iff_mul_le (by unfold q; positivity : 0 < q)).mpr
    exact (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hX
  have hL : 2 ^ (K * (2 * N)) ≤ L := period_fits K X hpos
  have hceil := ceil_fraction (lt_of_lt_of_le (Nat.two_pow_pos _) hL)
    (show 0 < 4 * d by positivity)
  refine ⟨(L - 1) / (4 * d) + 1, (hceil _).mp le_rfl, ?_⟩
  intro r _ hr
  exact (hceil _).mpr (prefix_lower hK hfair hden hN hr hL)

end Collatz
