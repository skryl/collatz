import Collatz.AdditiveBoundary

/-!
# The family of all deadlines is regular

A single shortcut step changes a fixed additive clock by a bounded
amount, so any discrepancy away from the initial region is supported
on a band whose mass tends to zero uniformly in the deadline.
-/

namespace Collatz.Additive

open Mean Passage Clock Filter Topology Finset
open scoped Classical

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}
  {E : ℕ → ℕ → Prop}

theorem step_band (ht : Tracks R a b P s E) {D : ℕ} (hd : |a|+|b| ≤ D)
    (k n : ℕ) (hn : 2^R < n) :
    |hit E k (shortcut n) - hit E k n| ≤ band E D k n := by
  have hw : |a+b*(n%2 : ℕ)| ≤ D := by
    refine (abs_add_le _ _).trans (le_trans ?_ hd)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n%2))]
    have h₁ : ((n%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show n%2 ≤ 1 by omega)
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg b) h₁)
  have hu : hit E k (shortcut n) ≤ hit E (k+D) n := by
    by_cases h' : E k (shortcut n)
    · obtain ⟨hp,hs⟩ := (ht.event _ _).mp h'
      have hp' := (ht.invariant n hn).mpr hp
      have he : E (k+D) n := by
        refine (ht.event _ _).mpr ⟨hp',?_⟩
        rw [ht.shift n hn hp', Nat.cast_add]
        exact add_le_add hs (abs_le.mp hw).2
      simp [hit,h',he]
    simpa only [hit,h',ite_false] using (hit_bound E (k+D) n).1
  have hl (hk : D ≤ k) : hit E (k-D) n ≤ hit E k (shortcut n) := by
    by_cases h' : E (k-D) n
    · obtain ⟨hp,hs⟩ := (ht.event _ _).mp h'
      have he : E k (shortcut n) := by
        refine (ht.event _ _).mpr ⟨(ht.invariant n hn).mp hp,?_⟩
        rw [ht.shift n hn hp, Nat.cast_sub hk] at hs
        linarith only [hs,(abs_le.mp hw).1]
      simp [hit,h',he]
    simpa only [hit,h',ite_false] using (hit_bound E k (shortcut n)).1
  have hs := hit_mono ht (show k ≤ k+D by omega) n
  unfold band
  rw [abs_le]
  split
  · rename_i hk
    have ht' := hit_mono ht (show k-D ≤ k by omega) n
    constructor <;> linarith only [ht',hu,hl hk,hs]
  constructor <;> linarith only [hu,hs,(hit_bound E k (shortcut n)).1,(hit_bound E k n).1]

/-- The same threshold works for every deadline in the whole clock. -/
theorem regular_clock (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) :
    Regular (hit E) := by
  apply regular_of_step (hit_bound E)
  intro ε he
  obtain ⟨D,hD⟩ := exists_nat_gt (|a|+|b|)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (band_small ht hh hp hr D (half_pos he))
  let B := 2^R + 1
  obtain ⟨L,hL⟩ := exists_nat_gt ((B:ℝ)/(ε/2))
  refine ⟨K+L, fun N hN k => ?_⟩
  have hb (n : ℕ) : |hit E k (shortcut n) - hit E k n| ≤ 1 := by
    obtain ⟨a₁,b₁⟩ := hit_bound E k (shortcut n)
    obtain ⟨a₂,b₂⟩ := hit_bound E k n
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (sum_except B N _ _ hb (band_nonneg ht D k)
    (step_band ht hD.le k)).trans ?_
  have ha := (div_lt_iff₀ (half_pos he)).mp (hL.trans_le (Nat.cast_le.mpr (by omega : L ≤ N)))
  linarith only [ha,hK N (by omega) k]

theorem regular_hit (ht : Tracks R a b P s E) (hr : 0 < rate a b) : Regular (hit E) := by
  obtain ⟨h,hh,hp⟩ := density P (2^R+1) (fun n hn => (ht.invariant n hn).symm)
  exact regular_clock ht hh hp hr

theorem regular_ordinary {t : ℕ} (ht : 0 < t) :
    Regular (hit (fun k => Deadline.By k t)) :=
  regular_hit (ordinary_tracks ht) (div_pos (by norm_num) drift_pos)

theorem regular_shortcut {t : ℕ} (ht : 0 < t) :
    Regular (hit (ShortcutBy t)) :=
  regular_hit (shortcut_tracks ht) (div_pos (by norm_num) drift_pos)

theorem regular_odd {t : ℕ} (ht : 0 < t) :
    Regular (hit (OddBy t)) :=
  regular_hit (odd_tracks ht) (div_pos (by norm_num) drift_pos)

end Collatz.Additive
