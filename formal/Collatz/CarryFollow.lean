import Collatz.CarryPath
import Collatz.CarryExact

/-! # Realizing a sequence of exact budgets on a single integer path -/

namespace Collatz.Carry

namespace Schedule

/-- Peel the current edge from an exact word certificate. -/
theorem peel {x n s a g : ℕ} (h : Arrives x (n+1) s a g) :
    ∃ e y, 0 < e ∧ e ≤ s ∧ 2^e*x = 3*y+1 ∧ Arrives y n (s-e) a g := by
  obtain ⟨w,hw,hl,rfl,b,hb,hm,hc⟩ := h
  cases w with
  | nil => simp at hl
  | cons e w =>
    obtain ⟨hp,hw'⟩ := positive_cons.mp hw
    have hlen : w.length = n := Nat.succ.inj hl
    have eq : 2^w.sum * (2^e*x) = 3*(3^n*b+code w) + 2^w.sum := by
      rw [List.sum_cons, pow_add, pow_succ 3 n, code_cons] at hc
      linear_combination hc
    have he : 2^e*x ≡ 1 [MOD 3] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((show Nat.Coprime 3 2 by decide).pow_right w.sum).gcd_eq_one)
      rw [eq,mul_one,add_comm]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    let y := 2^e*x / 3
    have hy : 2^e*x = 3*y+1 := by unfold y; unfold Nat.ModEq at he; omega
    refine ⟨e,y,hp,by simp,hy,w,hw',hlen,by simp,b,hb,hm,?_⟩
    rw [hy] at eq
    simp only [List.sum_cons,Nat.add_sub_cancel_left]
    have : 3 * (2^w.sum * y) = 3 * (3^n*b + code w) := by linear_combination eq
    omega

theorem done {x s a g : ℕ} (h : Arrives x 0 s a g) : s = 0 := by
  obtain ⟨w,_,hl,rfl,_⟩ := h
  simp [List.length_eq_zero_iff.mp hl]

theorem start_unit {x n s a g : ℕ} (h : Arrives x n s a g) : x % 3 ≠ 0 := by
  cases n with
  | zero => exact h.within
  | succ n =>
    obtain ⟨e,y,_,_,he,_⟩ := peel h
    intro h₀
    have h' := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h₀) (2^e)
    rw [he] at h'
    omega

/-- At time i with accumulated cost s, the current vertex still admits a
continuation to the scheduled cost at the end of its block. -/
def Live (B C : ℕ → ℕ) (i x s : ℕ) : Prop :=
  ∃ j, B j ≤ i ∧ i < B (j+1) ∧ C j ≤ s ∧ s ≤ C (j+1) ∧
    Arrives x (B (j+1)-i) (C (j+1)-s) 1 1

variable {B C : ℕ → ℕ}

def Possible (B C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, x % 3 ≠ 0 → Arrives x (B (j+1) - B j) (C (j+1) - C j) 1 1

theorem begin_block (h : Possible B C) (hb : StrictMono B) (hc : Monotone C)
    (j x : ℕ) (hx : x % 3 ≠ 0) : Live B C (B j) x (C j) :=
  ⟨j,le_rfl,hb (Nat.lt_succ_self _),le_rfl,hc (Nat.le_succ _),h j x hx⟩

theorem advance (h : Possible B C) (hb : StrictMono B) (hc : Monotone C)
    {i x s : ℕ} (hi : Live B C i x s) :
    ∃ e y, 0 < e ∧ 2^e*x = 3*y+1 ∧ Live B C (i+1) y (s+e) := by
  obtain ⟨j,hi₀,hi₁,hs₀,hs₁,ha⟩ := hi
  rw [show B (j+1)-i = B (j+1)-(i+1)+1 by omega] at ha
  obtain ⟨e,y,hp,he,hy,h'⟩ := peel ha
  refine ⟨e,y,hp,hy,?_⟩
  rw [Nat.sub_sub] at h'
  rcases eq_or_lt_of_le (show i+1 ≤ B (j+1) by omega) with hj|hj
  · have hu := start_unit h'
    rw [hj, Nat.sub_self] at h'
    have hcost := done h'
    rw [hj, show s+e = C (j+1) by omega]
    exact begin_block h hb hc (j+1) y hu
  · exact ⟨j,by omega,hj,by omega,by omega,h'⟩

def State (B C : ℕ → ℕ) (i : ℕ) := {z : ℕ × ℕ // Live B C i z.1 z.2}

theorem one (h : Possible B C) (hb : StrictMono B) (hc : Monotone C)
    (i : ℕ) (z : State B C i) : ∃ y : State B C (i+1), ∃ e : ℕ, 0 < e ∧
      2^e*z.val.1 = 3*y.val.1+1 ∧ y.val.2 = z.val.2 + e := by
  obtain ⟨e,y,hp,hy,h'⟩ := advance h hb hc z.property
  exact ⟨⟨(y,z.val.2+e),h'⟩,e,hp,hy,rfl⟩

theorem follow (h : Possible B C) (hb : StrictMono B) (hc : Monotone C)
    (hb₀ : B 0 = 0) (hc₀ : C 0 = 0) {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ p : Path, p.x 0 = x ∧ ∀ n, Live B C n (p.x n) (p.total n) := by
  have hi := begin_block h hb hc 0 x hx
  rw [hb₀,hc₀] at hi
  choose step hs using one h hb hc
  let z : (n : ℕ) → State B C n := Nat.rec (motive := fun n => State B C n)
    ⟨(x,0),hi⟩ step
  have hz (n : ℕ) : ∃ e : ℕ, 0 < e ∧ 2^e*(z n).val.1 = 3*(z (n+1)).val.1+1 ∧
      (z (n+1)).val.2 = (z n).val.2 + e := hs n (z n)
  choose e hp he ht using hz
  have hu (n : ℕ) : (z n).val.1 % 3 ≠ 0 := by
    obtain ⟨_,_,_,_,_,h'⟩ := (z n).property
    exact start_unit h'
  exact ⟨⟨fun n => (z n).val.1, e, fun n => (z n).val.2, hu,hp,he,rfl,ht⟩,
    rfl,fun n => (z n).property⟩

end Schedule
end Collatz.Carry
