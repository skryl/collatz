import Collatz.CarryWords

/-!
# Distinct reserve words on each unit

All L labels are chosen at unit states. The final step can also be
taken in two ways. Only half of these choices are needed.
-/

namespace Collatz.Carry
open Finset

private theorem reserve_finset (L x : ℕ) (hx : x % 3 ≠ 0) :
    ∃ W : Finset (List ℕ), W.card = 2^L ∧
      ∀ w ∈ W, w.length = L ∧ Positive w ∧ w.sum ≤ 6*L ∧
        ∃ y : ℕ, 2^w.sum*x = 3^L*y + code w := by
  induction L generalizing x with
  | zero => exact ⟨{[]}, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨e,f,y,z,he,hef,hf,hey,hfz,hy,hz⟩ := two_steps hx
    obtain ⟨Y,hY,hY'⟩ := ih y hy
    obtain ⟨Z,hZ,hZ'⟩ := ih z hz
    have hstep (u g : ℕ) (hpos : 0 < g) (hsix : g ≤ 6) (hu : 2^g * x = 3*u+1)
        (w : List ℕ) (hw : w.length = L ∧ Positive w ∧ w.sum ≤ 6*L ∧
          ∃ y : ℕ, 2^w.sum*u = 3^L*y + code w) :
        (g::w).length = L+1 ∧ Positive (g::w) ∧ (g::w).sum ≤ 6*(L+1) ∧
          ∃ y : ℕ, 2^(g::w).sum*x = 3^(L+1)*y + code (g::w) := by
      obtain ⟨hl,hp,hs,t,ht⟩ := hw
      refine ⟨by simp [hl],positive_cons.mpr ⟨hpos,hp⟩,by rw [List.sum_cons]; omega,t,?_⟩
      rw [List.sum_cons, pow_add, code_cons, pow_succ]
      calc
        _ = 2^w.sum * (2^g*x) := by ring
        _ = 2^w.sum + 3*(2^w.sum*u) := by rw [hu]; ring
        _ = _ := by rw [ht]; ring
    refine ⟨Y.image (List.cons e) ∪ Z.image (List.cons f), ?_, ?_⟩
    · have hd : Disjoint (Y.image (List.cons e)) (Z.image (List.cons f)) := by
        rw [disjoint_left]
        intro u hu hv
        obtain ⟨w,_,rfl⟩ := mem_image.mp hu
        obtain ⟨v,_,h⟩ := mem_image.mp hv
        exact hef.ne (List.cons.inj h).1.symm
      rw [card_union_of_disjoint hd,
          card_image_of_injective Y (show Function.Injective (List.cons e)
            from fun _ _ h => (List.cons.inj h).2),
          card_image_of_injective Z (show Function.Injective (List.cons f)
            from fun _ _ h => (List.cons.inj h).2),hY,hZ,pow_succ]
      omega
    · intro w hw
      rcases mem_union.mp hw with h|h
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact hstep y e he (by omega) hey v (hY' _ hv)
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact hstep z f (by omega) hf hfz v (hZ' _ hv)

theorem reserve_words (L x : ℕ) (hx : x % 3 ≠ 0) :
    ∃ f : Fin (2^(L-1)) → List ℕ, Function.Injective f ∧
      ∀ i, (f i).length = L ∧ Positive (f i) ∧ (f i).sum ≤ 6*L ∧
        ∃ y : ℕ, 2^(f i).sum*x = 3^L*y + code (f i) := by
  obtain ⟨W,hW,hw⟩ := reserve_finset L x hx
  let g := (equivFinOfCardEq hW).symm
  have h : 2^(L-1) ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => (g (Fin.castLE h i)).val, ?_, fun i => hw _ (g _).property⟩
  intro i j hij
  have hcast : Fin.castLE h i = Fin.castLE h j := g.injective (Subtype.ext hij)
  have hh := congrArg Fin.val hcast
  exact Fin.ext hh

end Collatz.Carry
