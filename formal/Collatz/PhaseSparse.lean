import Collatz.MeanPairs

/-!
# Avoiding an arbitrary finite set in a bounded time window

The cardinality estimates do not involve the sizes of the forbidden
integers themselves.
-/

namespace Collatz.Phase

open Finset Function

private theorem preimages {B : ℕ} (S : Finset ℕ) (hs : S.card ≤ B) (t : ℕ) :
    ∃ P : Finset ℕ, P.card + B ≤ 3^t * B ∧
      ∀ n, ∀ j < t, shortcut^[j] n ∈ S → n ∈ P := by
  induction t with
  | zero => exact ⟨∅, by simp, fun _ _ h => by omega⟩
  | succ t ih =>
    obtain ⟨P,hP,hi⟩ := ih
    let E := P.image (fun n => 2*n)
    let O := P.image (fun n => (2*n-1)/3)
    refine ⟨S ∪ E ∪ O, ?_, ?_⟩
    · have he : E.card ≤ P.card := card_image_le
      have ho : O.card ≤ P.card := card_image_le
      have h₁ := card_union_le S E
      have h₂ := card_union_le (S ∪ E) O
      rw [pow_succ, mul_right_comm, mul_comm _ 3]
      omega
    intro n j hj hm
    rw [mem_union, mem_union]
    cases j with
    | zero => exact Or.inl (Or.inl hm)
    | succ j =>
      rw [iterate_succ_apply] at hm
      have hu := hi _ j (by omega) hm
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · exact Or.inl (Or.inr (mem_image.mpr
          ⟨shortcut n, hu, by simp [shortcut,h]; omega⟩))
      · exact Or.inr (mem_image.mpr
          ⟨shortcut n, hu, by simp [shortcut,h]; omega⟩)

theorem sparse {B : ℕ} (S : Finset ℕ) (hs : S.card ≤ B) (t r : ℕ) :
    ∃ U : Finset ℕ, U.card ≤ r * (3^t * B) ∧
      ∀ n, n ∉ U → ∀ i < r, ∀ j < t, shortcut^[j] (n+i) ∉ S := by
  obtain ⟨P,hP,hi⟩ := preimages S hs t
  refine ⟨(range r).biUnion (fun i => P.image (fun x => x-i)), ?_, ?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => 3^t * B)
      (fun _ _ => card_image_le.trans (by omega : P.card ≤ 3^t * B))).trans_eq
    simp
  intro n hn i hri j hj hm
  exact hn (mem_biUnion.mpr ⟨i, mem_range.mpr hri,
    mem_image.mpr ⟨n+i, hi _ _ hj hm, by omega⟩⟩)

theorem sparse_sample {B : ℕ} (S : Finset ℕ) (hs : S.card ≤ B) (q : ℕ) :
    ∃ U : Finset ℕ, U.card ≤ B ∧ ∀ n, n ∉ U → 2*n+q ∉ S := by
  refine ⟨S.image (fun x => (x-q)/2), card_image_le.trans hs, ?_⟩
  intro n hn hm
  exact hn (mem_image.mpr ⟨2*n+q,hm,by omega⟩)

end Collatz.Phase
