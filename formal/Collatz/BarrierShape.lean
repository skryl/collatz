import Collatz.BarrierLayout
import Mathlib.Data.Finset.Prod

/-!
# Recording the counts and the rounded sum
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- The block positions are 0, u, b, b+u, k. Record four cumulative
counts, the count in the final block, and the two rounding parameters. -/
structure Shape where
  b : ℕ
  f : ℕ
  g : ℕ
  s : ℕ
  t : ℕ
  e : ℕ
  q : ℕ
  d : ℕ
  deriving DecidableEq

def shapes (k : ℕ) : Finset Shape :=
  let I := range (k+1)
  (I ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ range 5 ×ˢ range 6).image
    fun (b,f,g,s,t,e,q,d) => ⟨b,f,g,s,t,e,q,d⟩

theorem shapes_card (k : ℕ) : (shapes k).card ≤ 30 * (k+1)^6 := by
  unfold shapes
  refine card_image_le.trans ?_
  simp only [card_product, card_range]
  exact le_of_eq (by ring)

structure Shape.Fits (a : Shape) (k P u n : ℕ) (H : ℕ := 1) : Prop where
  left : u ≤ a.b
  right : a.b + u ≤ k
  f : oddInputs u n = a.f
  g : oddInputs a.b n = a.g
  s : oddInputs (a.b+u) n = a.s
  t : oddInputs k n = a.t
  e : oddInputs P (shortcut^[k] n) = a.e
  sum : rounded k P a.b u n + a.d = 2^P * a.q + H

private theorem count_le (i n : ℕ) : oddInputs i n ≤ i := by
  induction i generalizing n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [oddInputs]
    have := ih (shortcut n)
    omega

theorem shape_of_sum (k P b u n H : ℕ) (hu : u ≤ b) (hb : b+u ≤ k)
    (hpk : P ≤ k) (hs : ∃ q < 5, ∃ d < 6, rounded k P b u n + d = 2^P * q + H) :
    ∃ a ∈ shapes k, a.b = b ∧ a.Fits k P u n H := by
  obtain ⟨q,hq,d,hd,h⟩ := hs
  let e := oddInputs P (shortcut^[k] n)
  let f := oddInputs u n
  let g := oddInputs b n
  let s := oddInputs (b+u) n
  let t := oddInputs k n
  refine ⟨⟨b,f,g,s,t,e,q,d⟩, ?_, rfl, ⟨hu,hb,rfl,rfl,rfl,rfl,rfl,h⟩⟩
  refine mem_image.mpr ⟨(b,f,g,s,t,e,q,d), ?_, rfl⟩
  simp only [mem_product, mem_range]
  have hf : f ≤ u := count_le _ _
  have hg : g ≤ b := count_le _ _
  have hs : s ≤ b+u := count_le _ _
  have ht : t ≤ k := count_le _ _
  have he : e ≤ P := count_le _ _
  omega

theorem exists_shape (k P b u n : ℕ) (hu : u ≤ b) (hb : b+u ≤ k)
    (hp : 0 < P) (hpk : P ≤ k) (hn : n ≤ 2^k) :
    ∃ a ∈ shapes k, a.b = b ∧ a.Fits k P u n := by
  exact shape_of_sum k P b u n 1 hu hb hpk (rounded_pair k P b u n hu hb hp hn)

namespace Shape

def x (u n : ℕ) : ℕ := piece 0 u n
def y (a : Shape) (u n : ℕ) : ℕ := piece a.b u n
def z (k P n : ℕ) : ℕ := piece k P n
def v (a : Shape) (u n : ℕ) : ℕ := piece u (a.b-u) n
def w (a : Shape) (k u n : ℕ) : ℕ := piece (a.b+u) (k-(a.b+u)) n

/-- The right-hand side for the three active blocks once both intervening
words are known. -/
noncomputable def targetAt (a : Shape) (k P u H i j : ℕ) : ℕ :=
  2^P * a.q + H - (a.d + high P (k+P-u) a.g (a.b-u) i +
    high P (k+P-(a.b+u)) a.t (k-(a.b+u)) j)

noncomputable def target (a : Shape) (k P u : ℕ) : ℕ → ℕ → ℕ :=
  a.targetAt k P u 1

variable {a : Shape} {k P u n H : ℕ}

theorem Fits.last (h : a.Fits k P u n H) : oddInputs (k+P) n = a.t+a.e := by
  rw [oddInputs_add_steps, h.t, h.e]

theorem Fits.first_count (h : a.Fits k P u n H) : oddInputs u (x u n) = a.f := by
  simp only [x, piece, iterate_zero_apply, odd_mod, h.f]

theorem Fits.middle_count (h : a.Fits k P u n H) : oddInputs u (a.y u n) = a.s-a.g := by
  have hs := piece_count a.b u n
  rw [h.g, h.s] at hs
  unfold y
  omega

theorem Fits.last_count (h : a.Fits k P u n H) : oddInputs P (z k P n) = a.e := by
  rw [z, piece, odd_mod, h.e]

theorem Fits.count (h : a.Fits k P u n H) :
    oddInputs (a.b-u) (a.v u n) + oddInputs (k-(a.b+u)) (a.w k u n) +
      oddInputs u (x u n) + oddInputs u (a.y u n) + oddInputs P (z k P n) = a.t + a.e := by
  have h₁ := piece_count u (a.b-u) n
  have h₂ := piece_count a.b u n
  have h₃ := piece_count (a.b+u) (k-(a.b+u)) n
  rw [Nat.add_sub_of_le h.left, h.f] at h₁
  rw [Nat.add_sub_of_le h.right, h.t] at h₃
  rw [h.first_count, h.last_count]
  unfold v w y
  omega

theorem Fits.targetAt (h : a.Fits k P u n H) :
    high P (k+P) a.f u (x u n) + high P (k+P-a.b) a.s u (a.y u n) +
      high P P (a.t+a.e) P (z k P n) = a.targetAt k P u H (a.v u n) (a.w k u n) := by
  have hs := h.sum
  unfold rounded mark at hs
  rw [Nat.sub_zero, Nat.zero_add, Nat.add_sub_of_le h.left, Nat.add_sub_of_le h.right,
      Nat.add_sub_cancel_left, h.f, h.g, h.s, h.t, h.last] at hs
  unfold Shape.targetAt x y z v w
  omega

theorem Fits.target (h : a.Fits k P u n) :
    high P (k+P) a.f u (x u n) + high P (k+P-a.b) a.s u (a.y u n) +
      high P P (a.t+a.e) P (z k P n) = a.target k P u (a.v u n) (a.w k u n) := by
  exact h.targetAt

/-- Five equal local residues with the same shape give equal starts.
This argument uses the full unrounded sum before counting rounded sums. -/
theorem inputs_inj_of_mod {S : Finset ℕ}
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD 2^(k+P)] → i = j)
    (hs : ∀ n ∈ S, a.Fits k P u n H) :
    Set.InjOn (fun n => (a.v u n, a.w k u n, x u n, a.y u n, z k P n)) (S : Set ℕ) := by
  intro i hi j hj he
  simp only [Prod.mk.injEq, v, w, x, y, z] at he
  obtain ⟨hv,hw,hx,hy,hz⟩ := he
  have h := hs i hi
  have h' := hs j hj
  have ht : total k P a.b u i = total k P a.b u j := by
    unfold total contribution
    rw [Nat.zero_add, Nat.add_sub_of_le h.left, Nat.add_sub_of_le h.right,
      h.f, h.g, h.s, h.t, h.last, h'.f, h'.g, h'.s, h'.t, h'.last, hv, hw, hx, hy, hz]
  have hm := total_mod k P a.b u i h.left h.right
  rw [ht] at hm
  exact hinj i hi j hj (hm.symm.trans (total_mod k P a.b u j h.left h.right))

theorem inputs_inj {S : Finset ℕ} (hp : 0 < P) (hn : ∀ n ∈ S, n ≤ 2^k)
    (hs : ∀ n ∈ S, a.Fits k P u n) :
    Set.InjOn (fun n => (a.v u n, a.w k u n, x u n, a.y u n, z k P n)) (S : Set ℕ) := by
  apply inputs_inj_of_mod _ hs
  intro i hi j hj he
  have ht' : (2:ℕ)^k < 2^(k+P) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact he.eq_of_lt_of_lt ((hn i hi).trans_lt ht') ((hn j hj).trans_lt ht')

end Shape

end Collatz.Barrier
