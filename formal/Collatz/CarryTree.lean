import Collatz.CarryExact
import Collatz.CarryVisits

/-! # Exponentially many routes to one prescribed residue and cost -/

namespace Collatz.Carry
open Clock
open Return (Bits)

namespace Tree

/-- The leaf y is determined by the cleared affine identity. -/
def Leaf (x n s a g : ℕ) (w : List ℕ) (y : ℕ) : Prop :=
  Positive w ∧ w.length = n ∧ w.sum = s ∧ y%3 ≠ 0 ∧ y ≡ a [MOD 3^g] ∧
    2^s*x = 3^n*y+code w

variable {x y e s n a g : ℕ}

theorem Leaf.extend {w : List ℕ} {z : ℕ} (h : Leaf y n (s-e) a g w z)
    (he : 0 < e) (hs : e ≤ s) (hy : 2^e*x = 3*y+1) :
    Leaf x (n+1) s a g (e :: w) z := by
  obtain ⟨hw,hl,ht,hz,hm,hc⟩ := h
  refine ⟨positive_cons.mpr ⟨he,hw⟩,by simp [hl],by rw [List.sum_cons,ht]; omega,hz,hm,?_⟩
  rw [code_cons,ht,pow_succ 3 n]
  have hp : 2^s = 2^(s-e)*2^e := by rw [← pow_add,Nat.sub_add_cancel hs]
  rw [hp,mul_assoc,hy]
  linear_combination 3*hc

theorem fork (d : ℕ) (hx : x%3 ≠ 0) (ha : a%3 ≠ 0) (hg : 0 < g)
    (hs : 6*d + 2*3^(g+1) < s) :
    ∃ W : Bits d → List ℕ, Function.Injective W ∧
      ∀ t, ∃ y, Leaf x (d+2) s a g (W t) y := by
  induction d generalizing s x with
  | zero =>
    obtain ⟨w,hw,hl,ht,y,hy,hm,hc⟩ := arrive_two hx ha hg (s := s) (by omega)
    exact ⟨fun _ => w,fun _ _ _ => Subsingleton.elim (α := Unit) _ _,fun _ => ⟨y,hw,hl,ht,hy,hm,hc⟩⟩
  | succ d ih =>
    obtain ⟨e,f,y,z,he,hef,hf,hy,hz,hu,hv⟩ := two_steps hx
    obtain ⟨U,hi,hU⟩ := ih (s := s-e) hu (by omega)
    obtain ⟨V,hj,hV⟩ := ih (s := s-f) hv (by omega)
    let W : Bool × Bits d → List ℕ :=
      fun t => if t.1 then e :: U t.2 else f :: V t.2
    refine ⟨W, ?_, ?_⟩
    · change Function.Injective (W : Bool × Bits d → List ℕ)
      rintro ⟨b,u⟩ ⟨c,v⟩ h
      cases b <;> cases c <;> simp [W,hef.ne,hef.ne'] at h ⊢
      · exact hj h
      · exact hi h
    · change ∀ t : Bool × Bits d, ∃ y, Leaf x (d+1+2) s a g (W t) y
      rintro ⟨b,t⟩
      cases b
      · obtain ⟨u,hh⟩ := hV t
        exact ⟨u,hh.extend (by omega) (by omega) hz⟩
      · obtain ⟨u,hh⟩ := hU t
        exact ⟨u,hh.extend he (by omega) hy⟩

theorem edge (hx : 3 ≤ x) (he : 0 < e)
    (h : 2^e*x = 3*y+1) (hr : ReachesTarget 1 x) :
    1 < y ∧ y%2 = 1 ∧ ReachesTarget 1 y ∧
    shortcutVisit 1 y = shortcutVisit 1 x + e ∧ visit 1 y = visit 1 x + e + 1 := by
  have hy : 1 < y := by
    have := Nat.mul_le_mul (Nat.le_self_pow he.ne' (2:ℕ)) hx
    omega
  have ho : y%2 = 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [pow_succ', mul_assoc] at h
    omega
  obtain ⟨hv,hs,hu⟩ := extend_visits (by omega) hy ho he h
    ((reachesTarget_iff_shortcut _ _ (by decide)).mp hr)
  refine ⟨hy,ho,(reachesTarget_iff_shortcut _ _ (by decide)).mpr hv,hs,?_⟩
  rw [visit_eq_shortcut_add_odd _ _ (by decide),visit_eq_shortcut_add_odd 1 x (by decide),hs,hu]
  omega

theorem clocks {w : List ℕ} (hw : Positive w)
    (h : 2^w.sum*x = 3^w.length*y+code w)
    (hx : 3^w.length * 3 ≤ x) (ho : x%2 = 1) (hr : ReachesTarget 1 x) :
    y%2 = 1 ∧ ReachesTarget 1 y ∧ shortcutVisit 1 y = shortcutVisit 1 x + w.sum ∧
      visit 1 y = visit 1 x + w.sum + w.length := by
  induction w generalizing x with
  | nil =>
    simp only [List.sum_nil,pow_zero,List.length_nil,code_nil,one_mul,add_zero] at h
    simpa [← h] using And.intro ho hr
  | cons e w ih =>
    obtain ⟨hp,hw'⟩ := positive_cons.mp hw
    rw [List.length_cons,pow_succ] at hx
    have he : 2^w.sum * (2^e*x) = 3*(3^w.length*y + code w) + 2^w.sum := by
      rw [List.sum_cons, pow_add,List.length_cons,pow_succ,code_cons] at h
      linear_combination h
    have hmod : 2^e*x ≡ 1 [MOD 3] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((show Nat.Coprime 3 2 by decide).pow_right w.sum).gcd_eq_one)
      rw [he,mul_one,add_comm]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    let z := (2^e*x)/3
    have hz : 2^e*x = 3*z+1 := by unfold z; unfold Nat.ModEq at hmod; omega
    have hz' : 2^w.sum*z = 3^w.length*y + code w := by
      rw [hz] at he
      have : 3 * (2^w.sum*z) = 3 * (3^w.length*y + code w) := by linear_combination he
      omega
    have h₁ := Nat.one_le_pow w.length 3 (by decide)
    have h₂ := Nat.mul_le_mul_right x (Nat.le_self_pow hp.ne' (2:ℕ))
    obtain ⟨_,hoz,hrz,hs,hv⟩ := edge (by omega) hp hz hr
    obtain ⟨hoy,hry,hsy,hvy⟩ := ih hw' hz' (by omega) hoz hrz
    rw [List.sum_cons,List.length_cons]
    exact ⟨hoy,hry,by omega,by omega⟩

end Tree
end Collatz.Carry
