import Collatz.YLayout
import Collatz.BarrierShape

/-!
# Independent active lengths in the rounded shape
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function Shape
open scoped Classical

structure Fits (a : Shape) (k P L J n : ℕ) (H : ℕ := 1) : Prop where
  left : L ≤ a.b
  right : a.b + J ≤ k
  f : oddInputs L n = a.f
  g : oddInputs a.b n = a.g
  s : oddInputs (a.b+J) n = a.s
  t : oddInputs k n = a.t
  e : oddInputs P (shortcut^[k] n) = a.e
  sum : rounded k P a.b L J n + a.d = 2^P * a.q + H

private theorem count_le (i n : ℕ) : oddInputs i n ≤ i := by
  induction i generalizing n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [oddInputs]
    have := ih (shortcut n)
    omega

theorem shape_of_sum (k P b L J n H : ℕ) (hu : L ≤ b) (hb : b+J ≤ k)
    (hpk : P ≤ k) (hs : ∃ q < 5, ∃ d < 6, rounded k P b L J n + d = 2^P * q + H) :
    ∃ a ∈ shapes k, a.b = b ∧ Fits a k P L J n H := by
  obtain ⟨q,hq,d,hd,h⟩ := hs
  let e := oddInputs P (shortcut^[k] n)
  let f := oddInputs L n
  let g := oddInputs b n
  let s := oddInputs (b+J) n
  let t := oddInputs k n
  refine ⟨⟨b,f,g,s,t,e,q,d⟩, ?_, rfl, ⟨hu,hb,rfl,rfl,rfl,rfl,rfl,h⟩⟩
  refine mem_image.mpr ⟨(b,f,g,s,t,e,q,d), ?_, rfl⟩
  simp only [mem_product, mem_range]
  have hf : f ≤ L := count_le _ _
  have hg : g ≤ b := count_le _ _
  have hs : s ≤ b+J := count_le _ _
  have ht : t ≤ k := count_le _ _
  have he : e ≤ P := count_le _ _
  omega

/-- The right-hand side for the three active blocks once both intervening
words are known. -/
noncomputable def targetAt (a : Shape) (k P L J H i j : ℕ) : ℕ :=
  2^P * a.q + H - (a.d + high P (k+P-L) a.g (a.b-L) i +
    high P (k+P-(a.b+J)) a.t (k-(a.b+J)) j)

variable {a : Shape} {k P L J n H : ℕ}

theorem Fits.last (h : Fits a k P L J n H) : oddInputs (k+P) n = a.t+a.e := by
  rw [oddInputs_add_steps, h.t, h.e]

theorem Fits.first_count (h : Fits a k P L J n H) : oddInputs L (x L n) = a.f := by
  simp only [x, piece, iterate_zero_apply, odd_mod, h.f]

theorem Fits.middle_count (h : Fits a k P L J n H) : oddInputs J (a.y J n) = a.s-a.g := by
  have hs := piece_count a.b J n
  rw [h.g, h.s] at hs
  unfold y
  omega

theorem Fits.last_count (h : Fits a k P L J n H) : oddInputs P (z k P n) = a.e := by
  rw [z, piece, odd_mod, h.e]

theorem Fits.count (h : Fits a k P L J n H) :
    oddInputs (a.b-L) (a.v L n) + oddInputs (k-(a.b+J)) (a.w k J n) +
      oddInputs L (x L n) + oddInputs J (a.y J n) + oddInputs P (z k P n) = a.t + a.e := by
  have h₁ := piece_count L (a.b-L) n
  have h₂ := piece_count a.b J n
  have h₃ := piece_count (a.b+J) (k-(a.b+J)) n
  rw [Nat.add_sub_of_le h.left, h.f] at h₁
  rw [Nat.add_sub_of_le h.right, h.t] at h₃
  rw [h.first_count, h.last_count]
  unfold v w y
  omega

theorem Fits.targetAt (h : Fits a k P L J n H) :
    high P (k+P) a.f L (x L n) + high P (k+P-a.b) a.s J (a.y J n) +
      high P P (a.t+a.e) P (z k P n) = targetAt a k P L J H (a.v L n) (a.w k J n) := by
  have hs := h.sum
  unfold rounded mark at hs
  rw [Nat.sub_zero, Nat.zero_add, Nat.add_sub_of_le h.left, Nat.add_sub_of_le h.right,
      Nat.add_sub_cancel_left, h.f, h.g, h.s, h.t, h.last] at hs
  unfold Y.targetAt x y z v w
  omega

/-- Five equal local residues with the same shape give equal starts.
This argument uses the full unrounded sum before counting rounded sums. -/
theorem inputs_inj_of_mod {S : Finset ℕ}
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD 2^(k+P)] → i = j)
    (hs : ∀ n ∈ S, Fits a k P L J n H) :
    Set.InjOn (fun n => (a.v L n, a.w k J n, x L n, a.y J n, z k P n)) (S : Set ℕ) := by
  intro i hi j hj he
  simp only [Prod.mk.injEq, v, w, x, y, z] at he
  obtain ⟨hv,hw,hx,hy,hz⟩ := he
  have h := hs i hi
  have h' := hs j hj
  have ht : total k P a.b L J i = total k P a.b L J j := by
    unfold total contribution
    rw [Nat.zero_add, Nat.add_sub_of_le h.left, Nat.add_sub_of_le h.right,
      h.f, h.g, h.s, h.t, h.last, h'.f, h'.g, h'.s, h'.t, h'.last, hv, hw, hx, hy, hz]
  have hm := total_mod k P a.b L J i h.left h.right
  rw [ht] at hm
  exact hinj i hi j hj (hm.symm.trans (total_mod k P a.b L J j h.left h.right))

end Collatz.Barrier.Strong.Y
