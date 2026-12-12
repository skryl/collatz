import Collatz.BarrierShape
import Collatz.BarrierCollision
import Collatz.BarrierExcursion
import Collatz.BarrierOuter
import Collatz.BarrierRegularRate

/-!
# The cost of one shape for a regular trajectory
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

namespace Shape

/-- A shape is usable if it records the correct counts and supplies a separated middle block. -/
def Usable (a : Shape) (k m n : ℕ) : Prop :=
  n ∈ blocked k ∧ Regular k m n ∧ a.Fits k (1000*m) (973*m) n ∧
    NoSmall (1000*m) (k+1000*m-a.b) a.s

theorem usable_exists {k m n : ℕ} (hm : 100 ≤ m) (hk : 20000*m ≤ k)
    (hk' : k < 20000*(m+1)) (hn : n ∈ blocked k) (h : Regular k m n) :
    ∃ a ∈ shapes k, a.Usable k m n := by
  obtain ⟨b,hu,hb,hs⟩ := has_block hm hk hk' hn h
  obtain ⟨a,ha,hb',hf⟩ := exists_shape k (1000*m) b (973*m) n hu hb (by omega)
    (by omega) (mem_Icc.mp (mem_filter.mp hn).1).2
  refine ⟨a,ha,hn,h,hf,?_⟩
  rw [← hf.s, hb']
  exact hs

variable {a : Shape} {k m n : ℕ}

private theorem local_mem (hm : 100 ≤ m) (hn : a.Usable k m n) :
    a.v (973*m) n < 2^(a.b-973*m) ∧ a.w k (973*m) n < 2^(k-(a.b+973*m)) ∧
    x (973*m) n ∈ slab (1000*m) (973*m) a.f ∧
    a.y (973*m) n ∈ slab (1000*m) (973*m) (a.s-a.g) ∧
    z k (1000*m) n ∈ ending (1000*m) a.e := by
  obtain ⟨_,hr,h,_⟩ := hn
  have hb := h.right
  refine ⟨piece_lt _ _ _, piece_lt _ _ _, mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _),
    h.first_count, ?_⟩, mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _), h.middle_count, ?_⟩,
    mem_filter.mpr ⟨mem_range.mpr (piece_lt _ _ _), h.last_count⟩⟩
  · rw [x, piece, offset_mod]
    exact offset_small hm hr 0 (by omega)
  · rw [y, piece, offset_mod]
    exact offset_small hm hr _ hb

/-- The estimate holds for every subset of the indicated shape. -/
theorem card_one (hm : 100 ≤ m) (hk : 20000*m ≤ k) (hk' : k < 20000*(m+1))
    (S : Finset ℕ) (hS : ∀ n ∈ S, a.Usable k m n) :
    (S.card:ℝ) ≤ 2^k * (9658893/10000000:ℝ)^k := by
  obtain h | ⟨n,hn⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hn,hr,h,hs⟩ := hS n hn
  have h₀ := slope hm hk hk' hn (973*m) (by omega)
  have h₁ := slope hm hk hk' hn k (by omega)
  have h₂ := slope hm hk hk' hn (k+1000*m) le_rfl
  rw [h.f] at h₀
  rw [h.t] at h₁
  rw [h.last] at h₂
  have hu : 3^a.f ≤ 2^(1000*m) := by
    rw [← h.f]
    have hh := hr 0 (973*m) (by omega) le_rfl
    rw [iterate_zero_apply] at hh
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hl := h.left
  have hb := h.right
  apply regular_rate hm hk hk' (by positivity) h₁ h₂
  refine outer (1709000051/1000000000) (by norm_num) (by norm_num)
    (1000*m) (k+1000*m) (k+1000*m-a.b) a.f a.s (a.t+a.e)
    (973*m) a.f (a.s-a.g) a.e m k (a.b-973*m) (k-(a.b+973*m)) a.t
    (by omega) (first_list hm hk h₀ hu) (middle_list (by omega) (by omega) hs)
    S (x (973*m)) (a.y (973*m)) (z k (1000*m)) (a.v (973*m)) (a.w k (973*m))
    (a.target k (1000*m) (973*m)) ?_ (fun i hi => local_mem hm (hS i hi))
    (fun i hi => (hS i hi).2.2.1.count) (fun i hi => (hS i hi).2.2.1.target)
  exact inputs_inj (by omega) (fun i hi => (mem_Icc.mp (mem_filter.mp (hS i hi).1).1).2)
    (fun i hi => (hS i hi).2.2.1)

end Shape

end Collatz.Barrier
