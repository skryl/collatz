import Collatz.MeanPowers

/-!
# Arbitrarily many distinct products of powers in a narrow interval
-/

namespace Collatz.Additive

open Finset Mean

def Power23 (q : ℕ) : Prop := ∃ a b : ℕ, q = 2^a * 3^b

theorem Power23.mul {q r : ℕ} (hq : Power23 q) (hr : Power23 r) : Power23 (q*r) := by
  obtain ⟨a,b,rfl⟩ := hq
  obtain ⟨c,d,rfl⟩ := hr
  exact ⟨a+c,b+d,by rw [pow_add,pow_add]; ring⟩

theorem Power23.pos {q : ℕ} (hq : Power23 q) : 0 < q := by
  obtain ⟨a,b,rfl⟩ := hq
  positivity

private theorem pair (δ : ℝ) (hδ : 0 < δ) :
    ∃ u v : ℕ, Power23 u ∧ Power23 v ∧ u < v ∧ (v:ℝ) ≤ (1+δ)*u := by
  obtain ⟨a,b,h | h⟩ := Mean.small_ratio δ hδ
  · exact ⟨2^a,3^b,⟨a,0,by simp⟩,⟨0,b,by simp⟩,by exact_mod_cast h.1,
      by push_cast; exact h.2⟩
  · exact ⟨3^b,2^a,⟨0,b,by simp⟩,⟨a,0,by simp⟩,by exact_mod_cast h.1,
      by push_cast; exact h.2⟩

/-- A common sample length works for all dilations, with arbitrarily
small relative loss. Neither the size of the packet nor its width
depends on the sample or the label. -/
theorem powers (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Finset ℕ) (Q : ℕ), S.card = k ∧ Power23 Q ∧
      ∀ q ∈ S, Power23 q ∧ q ≤ Q ∧ (Q:ℝ) ≤ (1+ε)*q := by
  induction k generalizing ε with
  | zero => exact ⟨∅,1,rfl,⟨0,0,rfl⟩,by simp⟩
  | succ k ih =>
    let δ := min (ε/3) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hsq : (1+δ)*(1+δ) ≤ 1+ε := by
      have h := mul_le_mul_of_nonneg_left (show δ ≤ 1 from min_le_right _ _) hδ.le
      linarith [show δ ≤ ε/3 from min_le_left _ _]
    obtain ⟨u,v,hu,hv,hl,hr⟩ := pair δ hδ
    obtain ⟨S,Q,hS,hQ,hs⟩ := ih δ hδ
    have hn : v*Q ∉ S.image (fun q => u*q) := by
      intro hin
      obtain ⟨q,hq,h⟩ := mem_image.mp hin
      have hi := (Nat.mul_le_mul_left u (hs q hq).2.1).trans_lt
        (Nat.mul_lt_mul_of_pos_right hl hQ.pos)
      exact hi.ne h
    refine ⟨insert (v*Q) (S.image (fun q => u*q)),v*Q,?_,hv.mul hQ,?_⟩
    · rw [card_insert_of_notMem hn,card_image_of_injective,hS]
      exact fun _ _ h => Nat.eq_of_mul_eq_mul_left hu.pos h
    intro x hx
    rcases mem_insert.mp hx with rfl|hm
    · refine ⟨hv.mul hQ,le_rfl,?_⟩
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hz,hw⟩ := hs q hq
    refine ⟨hu.mul hp,Nat.mul_le_mul hl.le hz,?_⟩
    push_cast
    calc
      _ ≤ ((1+δ)*u)*((1+δ)*q) := mul_le_mul hr hw (by positivity) (by positivity)
      _ = ((1+δ)*(1+δ))*(u*q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (by positivity)

end Collatz.Additive
