import Collatz.CarryCut

/-! # Positive compositions for the regular mode -/

namespace Collatz.Carry

open Finset

private def raiseHead : List ℕ → List ℕ
  | [] => []
  | e :: w => (e+1) :: w

private theorem raiseHead_injective : Function.Injective raiseHead := by
  rintro (_ | ⟨e,w⟩) (_ | ⟨f,v⟩) <;> simp [raiseHead]

private theorem compositions (b m : ℕ) :
    ∃ W : Finset (List ℕ), W.card = b.choose m ∧
      ∀ w ∈ W, w.length = m+1 ∧ w.sum = b+1 ∧ ∀ e ∈ w, 0 < e := by
  induction b generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨{[1]}, by simp, by simp⟩
    | succ m => exact ⟨∅, by simp, by simp⟩
  | succ b ih =>
    cases m with
    | zero => exact ⟨{[b+2]}, by simp, by simp⟩
    | succ m =>
      obtain ⟨X,hX,hx⟩ := ih m
      obtain ⟨Y,hY,hy⟩ := ih (m+1)
      refine ⟨X.image (List.cons 1) ∪ Y.image raiseHead, ?_, ?_⟩
      · have hd : Disjoint (X.image (List.cons 1)) (Y.image raiseHead) := by
          rw [disjoint_left]
          intro u hu hv
          obtain ⟨w,_,rfl⟩ := mem_image.mp hu
          obtain ⟨v,hv,he⟩ := mem_image.mp hv
          have hp := (hy v hv).2.2
          cases v with
          | nil => simp [raiseHead] at he
          | cons e v =>
            have h := hp e (by simp)
            simp [raiseHead] at he
            omega
        rw [card_union_of_disjoint hd, card_image_of_injective X
          (show Function.Injective (List.cons 1) from fun _ _ h => (List.cons.inj h).2),
          card_image_of_injective Y raiseHead_injective,hX,hY,Nat.choose_succ_succ]
      · intro w hw
        rcases mem_union.mp hw with h|h
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          obtain ⟨hl,hs,hp⟩ := hx v hv
          simp [hl,hs,Nat.add_comm]
          exact hp
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
          obtain ⟨hl,hs,hp⟩ := hy v hv
          cases v with
          | nil => simp at hl
          | cons e v =>
            simp only [List.sum_cons] at hs
            simp only [raiseHead,List.length_cons,List.sum_cons]
            refine ⟨hl,by omega,?_⟩
            intro f hf
            rcases List.mem_cons.mp hf with rfl | h
            · omega
            exact hp _ (List.mem_cons_of_mem _ h)

/-- A distinct regular word for each binomial index. The last label is one. -/
theorem regular_words {L A : ℕ} (h : Admissible L A) :
    ∃ f : Fin ((A-2).choose (L-2)) → List ℕ, Function.Injective f ∧
      ∀ i, (f i).length = L ∧ (f i).sum = A ∧
        (∀ e ∈ f i, 0 < e) ∧ ∃ w, f i = w ++ [1] := by
  obtain ⟨W,hW,hw⟩ := compositions (A-2) (L-2)
  let g := (equivFinOfCardEq hW).symm
  refine ⟨fun i => (g i).val ++ [1], ?_, ?_⟩
  · intro i j h
    exact g.injective (Subtype.ext (List.append_cancel_right h))
  · intro i
    obtain ⟨hl,hs,hp⟩ := hw _ (g i).property
    have hL := h.1
    have hA := h.2.1
    refine ⟨by simp [hl]; omega, by simp [hs]; omega, ?_, _, rfl⟩
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact hp e h
    simp at h
    omega

end Collatz.Carry
