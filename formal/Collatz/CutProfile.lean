import Collatz.CutEquivalence

/-!
# All intermediate odd counts at a fixed ternary cut
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

/-- The finite initial segment tested by the cut. -/
def starts (a : ℕ) := (range (3^a)).filter fun x => 0 < x ∧ 2^a*(x+1) < 3^a

def maxCount (a k : ℕ) : ℕ := (starts a).sup (oddInputs k)

def peak (a k : ℕ) : ℕ := (shared k (ternary a k)).sup Prod.snd

variable {a k x : ℕ}

theorem mem_starts : x ∈ starts a ↔ Small a x := by
  rw [starts,mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_range.mpr h.lt,h⟩⟩

theorem count_step_bound {i j : ℕ} (h : i ≤ j) (n : ℕ) :
    oddInputs i n ≤ oddInputs j n ∧ oddInputs j n ≤ oddInputs i n + (j-i) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [oddInputs_add_steps]
  have := count_bound u (shortcut^[i] n)
  omega

/-- Remove residue two by taking a smaller odd predecessor. This can
only increase the odd count at each fixed deadline. -/
theorem lift_start (hx : Small a x) :
    ∃ y, Small a y ∧ y%3 ≠ 2 ∧ ∀ j, oddInputs j x ≤ oddInputs j y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x%3 = 2
    · let y := 2*(x/3)+1
      have hy : shortcut y = x := by rw [show y = 2*(x/3)+1 from rfl,shortcut_odd]; omega
      have hl : y < x := by unfold y; omega
      have hs : Small a y :=
        ⟨by unfold y; omega,lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hx.2⟩
      obtain ⟨z,hz,hr,ht⟩ := ih y hl hs
      refine ⟨z,hz,hr,?_⟩
      intro j
      refine le_trans ?_ (ht j)
      cases j with
      | zero => exact le_rfl
      | succ j =>
        have := (count_step_bound (Nat.le_succ j) x).2
        conv_rhs => rw [oddInputs,hy,show y%2=1 by unfold y; omega]
        simpa using this
    exact ⟨x,hx,h,fun _ => le_rfl⟩

theorem peak_upper (ha : 0 < a) (k : ℕ) : peak a k ≤ a + maxCount a k := by
  apply Finset.sup_le
  intro p hp
  rcases reduce ha hp with h | ⟨z,j,hz,hj,hs⟩
  · exact h.le.trans (Nat.le_add_right _ _)
  have hu : oddInputs k z ≤ maxCount a k :=
    le_sup (f := oddInputs k) (mem_starts.mpr hz)
  exact hs.le.trans (Nat.add_le_add_left ((count_step_bound hj z).1.trans hu) _)

private theorem near_start (hx : Small a x) :
    ∃ C : ℕ, ∀ k ≥ C, ∀ s ≤ oddInputs k x,
      ∃ p ∈ shared k (ternary a k), a+s ≤ p.2+C ∧ p.2 ≤ a+s+C := by
  obtain ⟨y,hy,hr,hq⟩ := lift_start hx
  obtain ⟨d,m,hd,ha,hm,hu,hr',he⟩ := place hy hr
  obtain ⟨C,hC⟩ := recover hd ha hm hu hr' he
  refine ⟨C+stepSize d,?_⟩
  intro k hk s hs
  obtain ⟨j,hj,h⟩ := intermediate y k s (hs.trans (hq k))
  obtain ⟨p,hp,h₁,h₂⟩ := hC k (min j (k-C)) (by omega)
  obtain ⟨hl,hb⟩ := count_step_bound (min_le_left j (k-C)) y
  exact ⟨p,hp,by omega,by omega⟩

/-- At fixed a, every count through the largest count of a tested start
can be realized, up to bounded error, on both sides of the same cut. -/
theorem near_counts (a : ℕ) :
    ∃ C : ℕ, ∀ k ≥ C, ∀ x ∈ starts a, ∀ s ≤ oddInputs k x,
      ∃ p ∈ shared k (ternary a k), a+s ≤ p.2+C ∧ p.2 ≤ a+s+C := by
  have h (x : ℕ) : ∃ C : ℕ, x ∈ starts a → ∀ k ≥ C, ∀ s ≤ oddInputs k x,
      ∃ p ∈ shared k (ternary a k), a+s ≤ p.2+C ∧ p.2 ≤ a+s+C := by
    by_cases hx : x ∈ starts a
    · obtain ⟨C,hC⟩ := near_start (mem_starts.mp hx)
      exact ⟨C,fun _ => hC⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose B hb using h
  refine ⟨(starts a).sup B,?_⟩
  intro k hk x hx s hs
  have hu := le_sup (f := B) hx
  obtain ⟨p,hp,hl,hr⟩ := hb x hx k (hu.trans hk) s hs
  exact ⟨p,hp,by omega,by omega⟩

/-- The largest shared odd count differs from the largest count on
the finite initial segment by a bounded amount, uniformly in k. -/
theorem peak_comparison {a : ℕ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ k : ℕ, maxCount a k ≤ peak a k + B ∧ peak a k ≤ maxCount a k + a := by
  obtain ⟨C,hC⟩ := near_counts a
  refine ⟨C,fun k => ⟨?_,(peak_upper ha k).trans_eq (Nat.add_comm _ _)⟩⟩
  apply Finset.sup_le
  intro x hx
  by_cases hk : C ≤ k
  · obtain ⟨p,hp,hl,_⟩ := hC k hk x hx _ le_rfl
    have hu : p.2 ≤ peak a k := le_sup (f := Prod.snd) hp
    omega
  exact (count_bound k x).trans (by omega)

theorem peak_of_resolution (ha : 0 < a) (hr : Resolves a) (k : ℕ) :
    2*peak a k ≤ k + 2*a + (range (3^a)).sup (Clock.shortcutVisit 1) + 1 := by
  have h : maxCount a k ≤ (k + (range (3^a)).sup (Clock.shortcutVisit 1) + 1)/2 := by
    apply Finset.sup_le
    intro x hx
    have := small_count hr (mem_starts.mp hx) k
    omega
  have := peak_upper ha k
  omega

end Collatz.Cut
