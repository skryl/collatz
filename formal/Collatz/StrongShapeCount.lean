import Collatz.StrongShape
import Collatz.StrongCollision
import Collatz.StrongOuter
import Collatz.StrongRegularRate

/-!
# The translated count at one choice of block data
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

open Shape

variable {a : Shape} {H d k m n : ℕ}

theorem Admissible.lists (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (ha : Admissible a H d k m n) :
    ∃ J₁ J₂ : Finset ℤ, J₁.card*J₂.card ≤ 2^(79*m+m/2) ∧
      ListOK J₁ (1000*m) (k+1000*m) a.f a.f (initialBound m a.f d) ∧
      ListOK J₂ (1000*m) (k+1000*m-a.b) a.s (a.s-a.g) (middleBound m d) := by
  have h₀ : 3^a.f ≤ 2^(1000*m+d) := by
    rw [← ha.fits.f]
    exact ha.first 0 (1000*m) le_rfl rfl
  obtain ⟨J₁,h₁,L₁⟩ := first_list (B := initialBound m a.f d) (G := 6*m/5) hm hk h₀
    (min_le_left _ _) (min_le_right _ _)
  have hb := ha.fits.right
  obtain ⟨J₂,h₂,L₂⟩ := middle_list (B := middleBound m d) (t := a.s-a.g)
    (d := 78*m+1-d) hm (by omega) ha.cut le_rfl
  refine ⟨J₁,J₂,(Nat.mul_le_mul h₁ h₂).trans ?_,L₁,L₂⟩
  rw [← pow_add]
  have hd := ha.le
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- All counts are fixed by the choice of record. They pay exactly the two
weight prices needed after summing over the two free intervening blocks. -/
theorem card_one (hm : 1000 ≤ m) (hk : 14000*m ≤ k) (hk' : k < 14000*(m+1))
    {lo : ℕ} (S : Finset ℕ) (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H d k m n) :
    (S.card:ℝ) ≤ 2^k * (965725/1000000:ℝ)^k := by
  obtain h | ⟨n,hn⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have ha := hS n hn
  have h := ha.fits
  have h₁ := ha.tall k (by omega)
  have h₂ := ha.tall (k+1000*m) le_rfl
  rw [h.t] at h₁
  rw [h.last] at h₂
  have hl := h.left
  have hb := h.right
  apply regular_rate hm hk hk' (by positivity) h₁ h₂
  let P := 1000*m
  refine outer (1709000051/1000000000) rfl P (k+P) (k+P-a.b) a.f a.s (a.t+a.e)
    a.f (a.s-a.g) a.e (initialBound m a.f d) (middleBound m d) (79*m+m/2) k
    (a.b-P) (k-(a.b+P)) a.t (by unfold P; omega) (ha.lists hm hk)
    S (x P) (a.y P) (z k P) (a.v P) (a.w k P) (a.targetAt k P P H)
    ?_ (fun i hi => (hS i hi).local_mem) (fun i hi => (hS i hi).fits.count)
    (fun i hi => (hS i hi).fits.targetAt)
  exact inputs_inj_of_mod (fun i hi j hj => interval_inj (hs i hi) (hs j hj))
    (fun i hi => (hS i hi).fits)

end Collatz.Barrier.Strong
