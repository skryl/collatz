import Collatz.PairClock

/-!
# One affine identity on each binary residue class

After t low bits, let z be the endpoint, q the number of odd inputs
and e the translation. Then 2^t z = 3^q n + e. Adding 2^t to n
preserves q and e and reverses the parity of the next input.
-/
namespace Collatz

def digitEnd : Nat → Nat → Nat
  | 0, n => n
  | t+1, n => short (digitEnd t n)

def digitCount : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n => digitCount t n + digitEnd t n%2

def digitShift : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n => if digitEnd t n%2=0 then digitShift t n else 3*digitShift t n + 2^t

theorem Invariant.short {S : Nat → Prop} (hs : Invariant S) (n : Nat) : S (Collatz.short n) ↔ S n := by
  by_cases hz : n=0
  · subst n; rfl
  have e := hs n (by omega)
  by_cases he : n%2=0
  · simpa [Collatz.short,step,he] using e.symm
  · have f := hs (step n) (step_pos (by omega))
    have ho : (3*n+1)%2=0 := by omega
    simpa [Collatz.short,step,he,ho] using (e.trans f).symm

theorem Invariant.digits {S : Nat → Prop} (hs : Invariant S) (t n : Nat) :
    S (digitEnd t n) ↔ S n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [digitEnd,hs.short,ih]

theorem digit_identity (t n : Nat) :
    2^t*digitEnd t n = 3^(digitCount t n)*n + digitShift t n := by
  induction t with
  | zero => simp [digitEnd,digitCount,digitShift]
  | succ t ih =>
    rw [digitEnd,digitCount,digitShift,Nat.pow_succ,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (digitEnd t n) with h|h
    · have h₂ : 2*short (digitEnd t n)=digitEnd t n := by simp [short,h]; omega
      rw [h,ite_eq_left rfl,Nat.add_zero,h₂,ih]
    · have h₂ : 2*short (digitEnd t n)=3*digitEnd t n+1 := by simp [short,h]; omega
      rw [h,ite_eq_right (by decide : (1:Nat)≠0),Nat.pow_succ,h₂]
      grind

theorem digit_period (t n : Nat) :
    digitEnd t (n+2^t) = digitEnd t n + 3^(digitCount t n) ∧
    digitCount t (n+2^t) = digitCount t n ∧ digitShift t (n+2^t) = digitShift t n := by
  induction t generalizing n with
  | zero => simp [digitEnd,digitCount,digitShift]
  | succ t ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih n
    obtain ⟨g₁,g₂,g₃⟩ := ih (n+2^t)
    rw [h₁,h₂] at g₁
    have he : n+2^(t+1)=n+2^t+2^t := by rw [Nat.pow_succ]; omega
    have hp : digitEnd t (n+2^t+2^t)%2 = digitEnd t n%2 := by rw [g₁]; omega
    rw [he,digitEnd,digitEnd,digitCount,digitCount,digitShift,digitShift,g₂,h₂,g₃,h₃,hp]
    refine ⟨?_,rfl,rfl⟩
    unfold short
    rcases Nat.mod_two_eq_zero_or_one (digitEnd t n) with h|h
    · rw [hp,h,g₁]
      simp only [Nat.add_zero,ite_true]
      omega
    · rw [hp,h,g₁,Nat.pow_succ]
      simp only [ite_eq_right (by decide : (1:Nat)≠0)]
      omega

theorem next_bit (t n : Nat) : digitEnd t n%2 + digitEnd t (n+2^t)%2=1 := by
  rw [(digit_period t n).1]
  have := three_odd (digitCount t n)
  omega

end Collatz
