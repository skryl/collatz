import Std

/-! A single starting value can cover at most B+1 distinct targets
in the first B steps, including step zero. -/
namespace Collatz

/-- Collect one witness per target, retaining each witness only once. -/
private theorem collect {xs : List Nat} {P : Nat → Prop} {R : Nat → Nat → Prop}
    (h : ∀ x ∈ xs, ∃ y, P y ∧ R x y) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ y ∈ ys, P y) ∧ ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨y, hp, hr⟩ := h x (by simp)
    obtain ⟨ys, hn, hall, hc⟩ := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    by_cases hy : y ∈ ys
    · refine ⟨ys, hn, hall, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact ⟨y, hy, hr⟩
      · exact hc z hzs
    · refine ⟨y :: ys, List.nodup_cons.mpr ⟨hy, hn⟩, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hp
        · exact hall z hzs
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact ⟨y, by simp, hr⟩
        · obtain ⟨w, hw, hzw⟩ := hc z hzs
          exact ⟨w, List.mem_cons_of_mem y hw, hzw⟩

/-- If every distinct target can be covered, the number of witnesses
needed is at least the number of targets divided by B+1. -/
theorem count_cover {xs : List Nat} {P : Nat → Prop} {B : Nat} (hx : xs.Nodup)
    (f : Nat → Nat → Nat)
    (h : ∀ x ∈ xs, ∃ y, P y ∧ ∃ j, j ≤ B ∧ f j y = x) :
    ∃ ys : List Nat, ys.Nodup ∧ xs.length ≤ ys.length * (B+1) ∧ ∀ y ∈ ys, P y := by
  obtain ⟨ys, hn, hp, hc⟩ := collect (R := fun x y => ∃ j, j ≤ B ∧ f j y = x) h
  refine ⟨ys, hn, ?_, hp⟩
  let images := fun y => (List.range (B+1)).map (fun j => f j y)
  have size (ws : List Nat) : (ws.flatMap images).length = ws.length * (B+1) := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
        Nat.add_comm]
      simp [images]
  rw [← size]
  apply hx.length_le_of_subset
  intro x hxs
  obtain ⟨y, hy, j, hj, hxy⟩ := hc x hxs
  exact List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), hxy⟩⟩

end Collatz
