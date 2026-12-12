import Collatz.CarryEndpoint

/-!
# Exact budgets with a prescribed terminal residue

Two additional gaps permit every sufficiently large total with an arbitrary
prescribed unit endpoint modulo any fixed power of three. The cost for the
two-gap adjustment is bounded independently of the supplied root.
-/

namespace Collatz.Carry

open Filter
open scoped Topology

private theorem ternary_cycle (n : ℕ) :
    ∃ k : ℕ, k % 3 = 1 ∧ 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n+1) * k := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    refine ⟨k * (1 + 3 * (3 ^ n * k) + 3 * (3 ^ n * k) ^ 2), ?_, ?_⟩
    · rw [Nat.mul_mod, hk]
      omega
    · rw [pow_succ 3 n, ← mul_assoc, pow_mul, he]
      rw [pow_succ 3 (n+1), pow_succ 3 n]
      ring

private theorem ternary_trit {x b z d k : ℕ}
    (h : x ≡ b + 3*z [MOD d]) (hb : b % 3 ≠ 0) (hd : d % 3 = 0) (hk : k % 3 = 1) :
    x ≡ b + 3*z [MOD d*3] ∨
    x ≡ b * (1+d*k) + 3*z [MOD d*3] ∨
    x ≡ b * (1+d*k)^2 + 3*z [MOD d*3] := by
  have aux (δ : ℕ) (hδ : x/d ≡ (b+3*z)/d + δ [MOD 3]) :
      x ≡ b + 3*z + d*δ [MOD d*3] := by
    have he := (hδ.mul_left' d).add_left (x % d)
    rw [Nat.mod_add_div, mul_add, h, ← add_assoc, Nat.mod_add_div] at he
    exact he
  have h₁ : b*k%3 = b%3 := by rw [Nat.mul_mod,hk,mul_one,Nat.mod_mod]
  have h₂ : b*(2*k+d*k^2)%3 = b*2%3 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod d, hd, hk]
    simp only [zero_mul,Nat.zero_mod,add_zero,mul_one,Nat.mod_mod]
    rw [← Nat.mul_mod]
  have H : x/d ≡ (b+3*z)/d + 0 [MOD 3] ∨
      x/d ≡ (b+3*z)/d + b*k [MOD 3] ∨
      x/d ≡ (b+3*z)/d + b*(2*k+d*k^2) [MOD 3] := by
    simp only [Nat.ModEq, Nat.add_mod ((b+3*z)/d), h₁, h₂, Nat.mul_mod b 2 3]
    grind
  rcases H with H | H | H
  · exact .inl (by simpa using aux 0 H)
  · right; left
    rw [show b*(1+d*k)+3*z = b+3*z+d*(b*k) by ring]
    exact aux _ H
  · right; right
    rw [show b*(1+d*k)^2+3*z = b+3*z+d*(b*(2*k+d*k^2)) by ring]
    exact aux _ H

theorem binary_unit_offset (n x z : ℕ) (hx : x % 3 ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 2*3^n ∧ x ≡ 2^e + 3*z [MOD 3^(n+1)] := by
  induction n with
  | zero =>
    by_cases h : x % 3 = 1
    · exact ⟨2, by decide, by decide, by norm_num [Nat.ModEq]; omega⟩
    · exact ⟨1, by decide, by decide, by norm_num [Nat.ModEq]; omega⟩
  | succ n ih =>
    obtain ⟨e,hp,he,h⟩ := ih
    obtain ⟨k,hk,hcycle⟩ := ternary_cycle n
    have hb : 2^e % 3 ≠ 0 := by
      intro h₀
      exact (show (3:ℕ).Prime by decide).not_dvd_one
        ((show Nat.Coprime 3 (2^e) from (show Nat.Coprime 3 2 by decide).pow_right _).gcd_eq_one ▸
         Nat.dvd_gcd (dvd_refl 3) (Nat.dvd_of_mod_eq_zero h₀))
    rw [pow_succ 3 (n+1), pow_succ 3 n]
    rcases ternary_trit h hb (by rw [pow_succ]; simp) hk with ht | ht | ht
    · exact ⟨e,hp,by omega,ht⟩
    · exact ⟨e+2*3^n,by omega,by omega,by rw [pow_add,hcycle]; exact ht⟩
    · exact ⟨e+2*3^n*2,by omega,by omega,by rw [pow_add,pow_mul,hcycle]; exact ht⟩

/-- Exact length, exact cost, and prescribed terminal residue.
The displayed identity is the cleared affine endpoint relation. -/
def Arrives (x n s a g : ℕ) : Prop :=
  ∃ w : List ℕ, Positive w ∧ w.length = n ∧ w.sum = s ∧
    ∃ y : ℕ, y % 3 ≠ 0 ∧ y ≡ a [MOD 3^g] ∧ 2^s*x = 3^n*y + code w

theorem Arrives.within {x n s a g : ℕ} (h : Arrives x n s a g) : Within n s x := by
  obtain ⟨w,hw,rfl,rfl,y,hy,_,he⟩ := h
  exact within_of_code hw hy he

theorem arrive_two {x s a g : ℕ} (hx : x % 3 ≠ 0) (ha : a % 3 ≠ 0)
    (hg : 0 < g) (hs : 2*3^(g+1) < s) : Arrives x 2 s a g := by
  have hx' : (2^s*x)%3 ≠ 0 :=
    fun h => ((show (3:ℕ).Prime by decide).dvd_mul.mp (Nat.dvd_of_mod_eq_zero h)).elim
      (fun h₂ => by have := (show (3:ℕ).Prime by decide).dvd_of_dvd_pow h₂; omega)
      (fun h₃ => hx (Nat.mod_eq_zero_of_dvd h₃))
  obtain ⟨e,hp,he,ht⟩ := binary_unit_offset (g+1) (2^s*x) (3*a+1) hx'
  have hlt := he.trans_lt hs
  have h3 : 3 ≤ s := by
    have := Nat.one_le_pow (g+1) 3 (by decide)
    omega
  have hle : 2^e+3 ≤ 2^s*x := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega : 0 < x))
    have hu : 2^e ≤ 2^(s-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hv : 2^2 ≤ 2^(s-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 2^s = 2^(s-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  rw [show 2^e+3*(3*a+1) = 9*a+(2^e+3) by ring,
    show 3^(g+1+1) = 9*3^g by rw [pow_succ,pow_succ]; ring] at ht
  have hu := ht.of_mul_right (3^g)
  unfold Nat.ModEq at hu
  let y := (2^s*x - (2^e+3))/9
  have hy : 2^s*x = 9*y + (2^e+3) := by
    unfold y
    omega
  rw [hy] at ht
  have hm : y ≡ a [MOD 3^g] :=
    Nat.ModEq.mul_left_cancel' (by decide : 9 ≠ 0) (Nat.ModEq.add_right_cancel' (2^e+3) ht)
  have h₃ : y % 3 ≠ 0 := by
    have hh : y % 3 = a % 3 := hm.of_dvd (dvd_pow_self 3 hg.ne')
    rwa [hh]
  exact ⟨[s-e,e],by simp [hp,hlt],rfl,by simp;omega,y,h₃,hm,by simpa using hy⟩

theorem Arrives.append {x y s a g n : ℕ} {w : List ℕ}
    (h : Arrives y n s a g) (hw : Positive w) (he : 2^w.sum*x = 3^w.length*y + code w) :
    Arrives x (w.length+n) (w.sum+s) a g := by
  obtain ⟨u,hu,rfl,rfl,z,hz,hm,hy⟩ := h
  refine ⟨w++u,positive_append.mpr ⟨hw,hu⟩,List.length_append,List.sum_append,z,hz,hm,?_⟩
  rw [code_append, pow_add, pow_add]
  linear_combination 2^u.sum * he + 3^w.length * hy

theorem arrive_all {x s a n g : ℕ} (hx : x % 3 ≠ 0) (ha : a % 3 ≠ 0)
    (hg : 0 < g) (hs : worst n + 2*3^(g+1) < s) :
    Arrives x (n+2) s a g := by
  obtain ⟨w,hw,rfl,hb,y,hy,he⟩ := code_of_within (covers_worst n x hx)
  have h := arrive_two (s := s-w.sum) hy ha hg (by omega)
  simpa only [Nat.add_sub_of_le (show w.sum ≤ s by omega)] using h.append hw he

end Collatz.Carry
