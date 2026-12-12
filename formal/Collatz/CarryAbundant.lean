import Collatz.CarryTree

/-! # Many simultaneous visits in each ternary unit class -/

namespace Collatz.Carry
open Clock

def Abundant (X d g u v : ℕ) : Prop :=
  ∀ a : ℕ, a%3 ≠ 0 → ∃ y : Fin (2^d) → ℕ, Function.Injective y ∧ ∀ j,
    X < 2*y j ∧ y j ≤ X ∧ y j%2 = 1 ∧ y j ≡ a [MOD 3^g] ∧
    ReachesTarget 1 (y j) ∧ shortcutVisit 1 (y j) = u ∧ visit 1 (y j) = v

namespace Tree

theorem finish {X x s g d : ℕ} (hx : 10 * 3^(d+2) ≤ x) (hu : x%3 ≠ 0)
    (ho : x%2 = 1) (hr : ReachesTarget 1 x) (hg : 0 < g) (hs : 6*d+2*3^(g+1) < s)
    (hl : 3*(3^(d+2)*X) ≤ 5*(2^s*x)) (hh : 2^s*x ≤ 3^(d+2)*X) :
    Abundant X d g (shortcutVisit 1 x + s) (visit 1 x + s + (d+2)) := by
  intro a ha
  obtain ⟨W,hi,hW⟩ := fork d hu ha hg hs
  choose y hy using hW
  let E := (Fintype.equivFinOfCardEq (Return.card_bits d)).symm
  refine ⟨y ∘ E, ?_, ?_⟩
  · intro i j he
    have he' : y (E i) = y (E j) := he
    obtain ⟨hi',hli,hsi,_,_,hci⟩ := hy (E i)
    obtain ⟨hj',hlj,hsj,_,_,hcj⟩ := hy (E j)
    rw [he'] at hci
    exact E.injective (hi (code_injective hi' hj' (hli.trans hlj.symm) (hsi.trans hsj.symm)
      (Nat.add_left_cancel (hci.symm.trans hcj))))
  intro j
  let w := W (E j)
  let z := y (E j)
  have hv : Leaf x (d+2) s a g w z := hy (E j)
  obtain ⟨hw,hℓ,ht,_,hm,he⟩ := hv
  have hclock := clocks (y := z) hw (x := x) (by rw [ht,hℓ,he])
      (by rw [hℓ]; omega) ho hr
  rw [hℓ,ht] at hclock
  have hb := code_le w
  rw [hℓ,ht,mul_comm] at hb
  have h₁ := Nat.mul_le_mul_left (2^s) hx
  have h₂ : 10*code w ≤ 2^s*x := by
    simpa only [mul_left_comm (2^s)] using
      (Nat.mul_le_mul_left 10 hb).trans (by linarith only [h₁])
  have h₃ := Nat.one_le_pow s 2 (by decide)
  have h₄ := Nat.one_le_pow (d+2) 3 (by decide)
  have hp := Nat.mul_le_mul h₃ (by omega : 1 ≤ x)
  have hl' : X < 2*z := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3^(d+2))
    rw [mul_left_comm]
    linarith only [he,hl,h₂,hp]
  have hh' : z ≤ X := le_of_mul_le_mul_left
    ((Nat.le_add_right _ _).trans (he.ge.trans hh)) (by positivity : 0 < 3^(d+2))
  exact ⟨hl',hh',hclock.1,hm,hclock.2⟩

theorem fill {X x s g d : ℕ} (hx : 20*3^(d+2) ≤ x) (hu : x%3 ≠ 0) (ho : x%2 = 1)
    (hr : ReachesTarget 1 x) (hg : 0 < g) (hs : 6*d+2*3^(g+1)+2 < s)
    (hl : 3^(d+2)*X < 2*(2^s*x)) (hh : 2^s*x ≤ 3^(d+2)*X) :
    ∃ u v : ℕ, Abundant X d g u v ∧
      shortcutVisit 1 x + s ≤ u ∧ u ≤ shortcutVisit 1 x + s + 2 ∧
      visit 1 x + s + d ≤ v ∧ v ≤ visit 1 x + s + d + 5 := by
  by_cases hb : 3*(3^(d+2)*X) ≤ 5*(2^s*x)
  · exact ⟨_,_,finish (by omega) hu ho hr hg (by omega) hb hh, by omega,by omega,by omega,by omega⟩
  obtain ⟨e,y,he,h₄,hy,hy'⟩ := cheap_step hu
  have hcost : e+(s+2-e) = s+2 := by omega
  have hid : 4*(2^s*x) = 3*(2^(s+2-e)*y) + 2^(s+2-e) := by
    rw [show 4*(2^s*x) = 2^(s+2)*x by rw [pow_add]; ring]
    conv_lhs => rw [← hcost,pow_add,mul_comm (2^e),mul_assoc,hy]
    ring
  have hpow := Nat.one_le_pow (d+2) 3 (by decide)
  have hyl : 10*3^(d+2) ≤ y := by
    have := Nat.mul_le_mul (Nat.le_self_pow he.ne' (2:ℕ)) hx
    omega
  have hb₁ := Nat.mul_le_mul_left (2^s) (show 20 ≤ x by omega)
  have hb₂ : 2^(s+2-e) ≤ 2^s*4 := by
    rw [show 2^s*4 = 2^(s+2) by rw [pow_add]; norm_num]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨_,hoy,hry,hsy,hvy⟩ := edge (by omega) he hy hr
  exact ⟨_,_,finish (X := X) (s := s+2-e) hyl hy' hoy hry hg (by omega)
    (by linarith only [hid,hl,hb₁,hb₂,Nat.zero_le (3^(d+2)*X)]) (by linarith only [hid,hb,Nat.zero_le (3^(d+2)*X),Nat.zero_le (2^(s+2-e))]),
    by omega,by omega,by omega,by omega⟩

end Tree
end Collatz.Carry
