import Collatz.Coverage

/-!
# Ordinary clocks and arithmetic progressions

All identities in this module are uniform in the progression index. We
count the odd rule and its subsequent halving as two ordinary steps.
-/

namespace Collatz

theorem steps_add (i j x : Nat) : steps (i+j) x = steps j (steps i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

theorem step_double (x : Nat) : step (2*x) = x := by simp [step]

theorem step_odd (x : Nat) : step (2*x+1) = 3*(2*x+1)+1 := by simp [step]

theorem steps_odd (x : Nat) : steps 2 (2*x+1) = 3*x+2 := by
  change step (step (2*x+1)) = _
  rw [step_odd, show 3*(2*x+1)+1 = 2*(3*x+2) by omega, step_double]

theorem steps_halve (i x : Nat) : steps i (2^i*x) = x := by
  induction i generalizing x with
  | zero => simp [steps]
  | succ i ih => rw [steps, Nat.pow_succ, Nat.mul_assoc, ih, step_double]

/-- The slope of one ordinary step, restricted to a parity class. -/
private theorem step_affine (x : Nat) : ∃ a : Nat, a ≤ 1 ∧
    ∀ n, step (x + 2*n) = step x + 6^a*n := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · refine ⟨0, by decide, ?_⟩
    intro n
    simp only [step, he, show (x+2*n)%2=0 by omega, ite_true, Nat.pow_zero]
    omega
  · refine ⟨1, by decide, ?_⟩
    intro n
    simp only [step, ho, show (x+2*n)%2=1 by omega, Nat.pow_one]
    split <;> omega

/-- On any progression of stride 2^t the ordinary t-step map is affine
with slope 6^a, where a counts the odd inputs. -/
theorem steps_six (t x : Nat) : ∃ a : Nat, a ≤ t ∧
    ∀ n, steps t (x+2^t*n) = steps t x + 6^a*n := by
  induction t with
  | zero => exact ⟨0, by decide, by simp [steps]⟩
  | succ t ih =>
    obtain ⟨a, ha, hf⟩ := ih
    obtain ⟨v, hv, hg⟩ := step_affine (steps t x)
    refine ⟨v+a, by omega, ?_⟩
    intro n
    rw [steps, Nat.pow_succ, Nat.mul_assoc, hf, Nat.mul_left_comm (6^a), hg,
      steps, Nat.pow_add, Nat.mul_assoc]

theorem steps_affine (t x : Nat) : ∃ c : Nat, 0 < c ∧ c ∣ 6^t ∧
    ∀ n, steps t (x+2^t*n) = steps t x + c*n := by
  obtain ⟨a, ha, hf⟩ := steps_six t x
  exact ⟨_, Nat.pow_pos (by decide), Nat.pow_dvd_pow _ ha, hf⟩

/-- Separate the exact power of two in a positive integer. -/
theorem factor_two {n : Nat} (hn : 0 < n) :
    ∃ i a : Nat, n = 2^i * (2*a+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · obtain ⟨i, a, hi⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨i+1, a, by rw [Nat.pow_succ', Nat.mul_assoc, ← hi]; omega⟩
    · exact ⟨0, n/2, by simp; omega⟩

/-- An odd stride lets us prescribe any finite string of low bits.
Only the residue 2^i modulo 2^(i+1) is needed here. -/
theorem choose_order {m : Nat} (hm : m%2=1) (x i : Nat) :
    ∃ s u : Nat, x + m*s = 2^i*(2*u+1) := by
  induction i generalizing x with
  | zero =>
    refine ⟨1-x%2, (x+m*(1-x%2))/2, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp <;> omega
  | succ i ih =>
    obtain ⟨s, u, he⟩ := ih ((x+m*(x%2))/2)
    refine ⟨x%2 + 2*s, u, ?_⟩
    rw [Nat.pow_succ', Nat.mul_assoc, ← he, Nat.mul_add, Nat.mul_left_comm m 2]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp <;> omega

/-- The two slope exponents a,b correct for previously used odd steps.
The times i,j are fixed across the entire subprogression. -/
def Fuse (a b x m y n : Nat) : Prop :=
  ∃ r p i j : Nat, 0 < p ∧ a+i = b+j ∧
    ∀ k, steps i (x + m*(r+p*k)) = steps j (y + n*(r+p*k))

theorem Fuse.symm {a b x m y n : Nat} (h : Fuse a b x m y n) : Fuse b a y n x m := by
  obtain ⟨r,p,i,j,hp,ht,hk⟩ := h
  exact ⟨r,p,j,i,hp,ht.symm,fun k => (hk k).symm⟩

theorem Fuse.offset {a b x m y n : Nat} (h : Fuse a b x m y n) (c : Nat) :
    Fuse (c+a) (c+b) x m y n := by
  obtain ⟨r,p,i,j,hp,ht,hk⟩ := h
  exact ⟨r,p,i,j,hp,by omega,hk⟩

/-- First select a residue, then use a merger for the remaining forms. -/
theorem Fuse.prepend {a b x m y n A B X M Y N s p i j : Nat}
    (h : Fuse A B X M Y N) (hp : 0 < p) (ht : a+i+B = b+j+A)
    (hx : ∀ k, steps i (x + m*(s+p*k)) = X+M*k)
    (hy : ∀ k, steps j (y + n*(s+p*k)) = Y+N*k) :
    Fuse a b x m y n := by
  obtain ⟨r,q,u,v,hq,huv,hk⟩ := h
  refine ⟨s+p*r,p*q,i+u,j+v,Nat.mul_pos hp hq,by omega,?_⟩
  intro k
  rw [show s+p*r+p*q*k=s+p*(r+q*k) by grind, steps_add, steps_add j, hx, hy, hk]

end Collatz
