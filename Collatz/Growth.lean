import Collatz.Coverage
import Collatz.Branching
import Collatz.Count

/-!
# Growth inside a progression

The uniform bound B lets us transfer counts from an entire level of the
inverse tree into one prescribed progression. Paths may coalesce, so the
number transferred must be discounted by a factor of at most B+1.
-/

namespace Collatz

/-- At least 2^d distinct positive members of S in the progression
r + m*k up to C * 22^d, for every natural d and a single constant C. -/
def Many (S : Nat → Prop) (m r : Nat) : Prop :=
  ∃ C : Nat, ∀ d : Nat, ∃ ys : List Nat, ys.Nodup ∧ 2^d ≤ ys.length ∧
    ∀ y ∈ ys, 0 < y ∧ y ≤ C * 22^d ∧ (∃ k : Nat, y = r + m*k) ∧ S y

theorem Many.mono {S T : Nat → Prop} {m r : Nat} (h : Many S m r)
    (hst : ∀ y, 0 < y → S y → T y) : Many T m r := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, fun d => ?_⟩
  obtain ⟨ys, hn, hl, hy⟩ := hc d
  refine ⟨ys, hn, hl, ?_⟩
  intro y hmem
  obtain ⟨hpos, hle, he, hs⟩ := hy y hmem
  exact ⟨hpos, hle, he, hst y hpos hs⟩

/-- Every component has a power-law lower bound in every progression. -/
theorem component_growth {x : Nat} (hx : 0 < x) (m r : Nat) (hm : 0 < m) :
    Many (Linked x) m r := by
  obtain ⟨a, ha, hmod⟩ := component_mod hx 6 1 (by decide)
  obtain ⟨B, hb⟩ := uniform_progression m r 0 hm
  let C := 2^B * 22^B * a
  refine ⟨C, ?_⟩
  intro d
  obtain ⟨xs, hn, hlen, hxs⟩ :=
    tree_growth (a := a) (by omega) (by omega) (B+d)
  let S (y : Nat) := 0 < y ∧ y ≤ C * 22^d ∧ (∃ k, y = r + m*k) ∧ Linked x y
  have cover : ∀ z ∈ xs, ∃ y, S y ∧ ∃ j, j ≤ B ∧ steps j y = z := by
    intro z hz
    obtain ⟨_, h3, hbound, hpath⟩ := hxs z hz
    obtain ⟨k, hk, j, hj, he⟩ := hb z h3
    let y := r + m*k
    have hy : 0 < y := Nat.add_pos_right r (Nat.mul_pos hm hk)
    refine ⟨y, ⟨hy, ?_, ⟨k, rfl⟩, ?_⟩, j, hj, he⟩
    · calc
        y ≤ 2^j * steps j y := steps_bound j y
        _ = 2^j * z := by rw [show steps j y = z from he]
        _ ≤ 2^B * (22^(B+d) * a) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) hbound
        _ = C * 22^d := by unfold C; rw [Nat.pow_add]; ac_rfl
    · have reach := steps_reach j y
      rw [show steps j y = z from he] at reach
      exact ha.trans ((reach.trans hpath).linked hy).symm
  obtain ⟨ys, hys, hcount, hall⟩ := count_cover hn steps cover
  refine ⟨ys, hys, ?_, hall⟩
  have hB : B+1 ≤ 2^B := Nat.lt_two_pow_self
  rw [hlen, Nat.pow_add, Nat.mul_comm] at hcount
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left (2^d) hB) hcount) (by omega)

/-- Both colors of a proper invariant cut must be numerous in every progression. -/
theorem cut_growth {S : Nat → Prop} (hs : Invariant S) {x z : Nat}
    (hx : 0 < x) (hz : 0 < z) (hsx : S x) (hsz : ¬ S z)
    (m r : Nat) (hm : 0 < m) : Many S m r ∧ Many (fun y => ¬ S y) m r :=
  ⟨(component_growth hx m r hm).mono (fun _ _ h => (h.iff_of_invariant hs).mp hsx),
   (component_growth hz m r hm).mono (fun _ _ h hy => hsz ((h.iff_of_invariant hs).mpr hy))⟩

/-- One progression too sparse in counterexamples would suffice.
The sparsity condition itself is open. -/
theorem conjecture_iff_sparse (m r : Nat) (hm : 0 < m) :
    Conjecture ↔ ¬ Many (fun y => ¬ Reaches y 1) m r := by
  constructor
  · rintro h ⟨_, hc⟩
    obtain ⟨ys, _, hlen, hy⟩ := hc 0
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨hpos, _, _, hno⟩ := hy y (by simp)
      exact hno (h y hpos)
  · intro hs x hx
    exact Classical.byContradiction fun hno =>
      hs (cut_growth reaches_one_invariant (by decide : 0 < 1) hx .refl hno m r hm).2

end Collatz
