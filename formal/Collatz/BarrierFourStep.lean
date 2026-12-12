import Collatz.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Peeling the first bit in weighted four-copy collisions

Conditionally on a first bit, the next residue after the shortcut map ranges
over a complete binary period. Multiplying a congruence by three allows
both affine substitutions to be written with integer coefficients.
-/

namespace Collatz.Barrier.Four

open Finset

noncomputable def sum4 (m : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ range m, ∑ y ∈ range m, ∑ z ∈ range m, ∑ w ∈ range m, F x y z w

private theorem peel (m : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (2*m), f x) = ∑ e ∈ range 2, ∑ y ∈ range m, f (e+2*y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ, sum_add_distrib, Nat.add_comm (2*m)]
    ring

theorem split (u : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    sum4 (2^(u+1)) F = sum4 2 fun e f g h =>
      sum4 (2^u) fun x y z w => F (e+2*x) (f+2*y) (g+2*z) (h+2*w) := by
  unfold sum4
  rw [pow_succ']
  simp only [peel]
  simp only [sum_comm (s := range (2 ^ u)) (t := range 2)]

def child (u e x : ℕ) : ℕ := shortcut (e+2*x) % 2^u

private theorem perm (u e : ℕ) (F : ℕ → ℝ) :
    (∑ x ∈ range (2^u), F (child u e x)) = ∑ y ∈ range (2^u), F y := by
  have hm : Set.MapsTo (child u e) (↑(range (2^u))) (↑(range (2^u))) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hi : Set.InjOn (child u e) (↑(range (2^u))) := by
    intro x hx y hy h
    have hc : shortcut (e+2*x) ≡ shortcut (e+2*y) [MOD 2^u] := h
    rw [shortcut_add_two_mul, shortcut_add_two_mul] at hc
    have cop : (2^u).Coprime (3^(e%2)) :=
      (Nat.Coprime.pow_left u (by decide : Nat.Coprime 2 3)).pow_right _
    exact (Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hc)).eq_of_lt_of_lt
        (mem_range.mp hx) (mem_range.mp hy)
  exact sum_nbij (child u e) (fun _ h => hm h) hi
    (surjOn_of_injOn_of_card_le _ hm hi (le_refl _)) (fun _ _ => rfl)

theorem perm4 (u e f g h : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (sum4 (2^u) fun x y z w => F (child u e x) (child u f y) (child u g z)
      (child u h w)) = sum4 (2^u) F := by
  unfold sum4
  rw [perm u e (fun x => ∑ y ∈ range (2^u), ∑ z ∈ range (2^u), ∑ w ∈ range (2^u),
    F x (child u f y) (child u g z) (child u h w))]
  refine sum_congr rfl fun x _ => ?_
  rw [perm u f (fun y => ∑ z ∈ range (2^u), ∑ w ∈ range (2^u),
    F x y (child u g z) (child u h w))]
  refine sum_congr rfl fun y _ => ?_
  rw [perm u g (fun z => ∑ w ∈ range (2^u), F x y z (child u h w))]
  exact sum_congr rfl fun z _ => perm u h (F x y z)


theorem charge (u e x : ℕ) (he : e < 2) :
    oddInputs (u+1) (e+2*x) = oddInputs u (child u e x) + e := by
  rw [oddInputs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  unfold child
  rw [← oddInputs_lift u (_ % 2^u) (shortcut (e+2*x) / 2^u), Nat.mod_add_div]

def cf (c : ℤ) (e : ℕ) : ℤ := (3-2*(e:ℤ))*c

theorem cf_odd (c : ℤ) (hc : c % 2 = 1) (e : ℕ) : cf c e % 2 = 1 := by
  rw [cf, Int.mul_emod, hc, show (3 - 2 * (e:ℤ)) % 2 = 1 by omega]
  decide

private theorem scale (u e x : ℕ) (he : e < 2) (c : ℤ) :
    3 * (c * (↑(e+2*x : ℕ) : ℤ)) ≡
      2 * (cf c e * (child u e x : ℤ)) - c * (e:ℤ) [ZMOD 2^(u+1)] := by
  have ht : (shortcut (e+2*x) : ℤ) ≡ (child u e x : ℤ) [ZMOD 2^u] := by
    have ht := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (shortcut (e+2*x)) (2^u)).symm
    simpa only [child, Nat.cast_pow, Nat.cast_ofNat] using ht
  rw [pow_succ']
  have heq : 3 * (c * (↑(e+2*x : ℕ) : ℤ)) =
      2 * (cf c e * (shortcut (e+2*x) : ℤ)) - c * (e:ℤ) := by
    rcases show e = 0 ∨ e = 1 by omega with h | h <;> rw [h]
    · rw [zero_add, shortcut_even, cf]
      push_cast
      ring
    · rw [Nat.add_comm, shortcut_odd, cf]
      push_cast
      ring
  rw [heq]
  exact (Int.ModEq.mul_left' (ht.mul_left (cf c e))).sub (Int.ModEq.refl _)


def lin (A B C D : ℤ) (x y z w : ℕ) : ℤ := A*x+B*y+C*z+D*w

def shift (A B C D j : ℤ) (e f g h : ℕ) : ℤ :=
  3*j+lin A B C D e f g h

private theorem halve {u : ℕ} {X J : ℤ} (h : (2*X-J) % 2^(u+1) = 0) :
    J % 2 = 0 ∧ (X-J/2) % 2^u = 0 := by
  rw [pow_succ'] at h
  have d : 2*2^u ∣ 2*X-J := Int.dvd_of_emod_eq_zero h
  have h₂ := Int.emod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 2 (2^u)) d)
  have hJ : J % 2 = 0 := by omega
  rw [show 2*X-J=2*(X-J/2) by omega] at d
  exact ⟨hJ, Int.emod_eq_zero_of_dvd ((Int.mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).1 d)⟩

theorem reduce (u : ℕ) (A B C D j : ℤ)
    (ha : A%2=1) (hb : B%2=1) (hc : C%2=1) (hd : D%2=1)
    (e f g h x y z w : ℕ) (he : e < 2) (hf : f < 2) (hg : g < 2) (hh : h < 2)
    (ht : (lin A B C D (e+2*x) (f+2*y) (g+2*z) (h+2*w) - j) % 2^(u+1) = 0) :
    ((e:ℤ)+f+g+h)%2=j%2 ∧
    (lin (cf A e) (cf B f) (cf C g) (cf D h)
      (child u e x) (child u f y) (child u g z) (child u h w) -
        shift A B C D j e f g h / 2) % 2^u = 0 := by
  have hs := (((scale u e x he A).add (scale u f y hf B)).add
    (scale u g z hg C)).add (scale u h w hh D)
  have h₁ := (hs.sub (Int.ModEq.refl (3*j))).symm
  rw [show 2*(cf A e * (child u e x:ℤ))-A*(e:ℤ) +
      (2*(cf B f * (child u f y:ℤ))-B*(f:ℤ)) +
      (2*(cf C g * (child u g z:ℤ))-C*(g:ℤ)) +
      (2*(cf D h * (child u h w:ℤ))-D*(h:ℤ)) - 3*j =
      2 * lin (cf A e) (cf B f) (cf C g) (cf D h)
      (child u e x) (child u f y) (child u g z) (child u h w) -
      shift A B C D j e f g h by unfold shift lin; ring] at h₁
  have h₂ : lin A B C D (e+2*x) (f+2*y) (g+2*z) (h+2*w) - j ≡ 0 [ZMOD 2^(u+1)] :=
    ht.trans (Int.zero_emod _).symm
  have h₃ := h₂.mul_left 3
  rw [lin, mul_zero, mul_sub, mul_add, mul_add, mul_add] at h₃
  obtain ⟨hp, hsuf⟩ := halve (Eq.trans (h₁.trans h₃) (Int.zero_emod _))
  refine ⟨?_, hsuf⟩
  unfold shift lin at hp
  have hp₁ : A*e%2=(e:ℤ)%2 := by rw [Int.mul_emod, ha, one_mul, Int.emod_emod]
  have hp₂ : B*f%2=(f:ℤ)%2 := by rw [Int.mul_emod, hb, one_mul, Int.emod_emod]
  have hp₃ : C*g%2=(g:ℤ)%2 := by rw [Int.mul_emod, hc, one_mul, Int.emod_emod]
  have hp₄ : D*h%2=(h:ℤ)%2 := by rw [Int.mul_emod, hd, one_mul, Int.emod_emod]
  omega

end Collatz.Barrier.Four
