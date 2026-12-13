import Collatz.Density

/-!
# An integer test for convergence of a harmonic subseries

Dividing dyadicCost P 0 1 k by 2^k gives the sum, for j from 1
to k, of the proportions of P in [0,2^j). Boundedness is equivalent
to convergence of the sum of 1/(n+1) over P. The proof of the tail
estimate needs no real numbers or completeness axiom.
-/
namespace Collatz

noncomputable def dyadicCost (P : Nat → Prop) (a n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 * dyadicCost P a n k + tally P (2^(k+1)*a) (2^(k+1)*n)

def HarmonicFinite (P : Nat → Prop) : Prop :=
  ∃ C : Nat, ∀ k, dyadicCost P 0 1 k ≤ C*2^k

theorem dyadic_add (P : Nat → Prop) (a m n k : Nat) :
    dyadicCost P a (m+n) k = dyadicCost P a m k + dyadicCost P (a+m) n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dyadicCost,ih,Nat.mul_add,tally_add]
    omega

theorem dyadic_split (P : Nat → Prop) (i k : Nat) :
    dyadicCost P 0 1 (i+k)=2^k*dyadicCost P 0 1 i + dyadicCost P 0 (2^i) k := by
  induction k with
  | zero => simp [dyadicCost]
  | succ k ih =>
    rw [Nat.add_succ,dyadicCost,ih,dyadicCost,Nat.add_assoc i k 1,Nat.pow_add 2 i (k+1),
      Nat.mul_zero,Nat.mul_zero,Nat.mul_one,Nat.mul_comm (2^i),Nat.pow_succ' (n := k),
      Nat.mul_assoc 2 (2^k) (dyadicCost P 0 1 i)]
    omega

theorem HarmonicFinite.subset {P Q : Nat → Prop} (h : HarmonicFinite Q)
    (hi : ∀ x, P x → Q x) : HarmonicFinite P := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun k => Nat.le_trans ?_ (h k)⟩
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [dyadicCost,dyadicCost]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (tally_subset hi _ _)

theorem HarmonicFinite.tails {P : Nat → Prop} (h : HarmonicFinite P) (d : Nat) :
    ∃ m, 0<m ∧ ∀ k, d*dyadicCost P 0 m k < 2^k*m := by
  obtain ⟨C,h⟩ := h
  let Q := fun t => ∀ k, d*dyadicCost P 0 1 k < t*2^k
  have h₀ : ¬ Q 0 := fun e => by have := e 0; simp at this
  have h₁ : Q (d*C+1) := by
    intro k
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (h k))
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  obtain ⟨t,_,ht,ht'⟩ := crossing h₀ h₁
  obtain ⟨i,hi⟩ := Classical.not_forall.mp ht
  have he : t*2^i ≤ d*dyadicCost P 0 1 i := Nat.le_of_not_gt hi
  refine ⟨2^i,Nat.two_pow_pos _,?_⟩
  intro k
  have hu := ht' (i+k)
  rw [dyadic_split,Nat.pow_add,Nat.mul_add,Nat.mul_left_comm d (2^k),Nat.succ_mul,
    ← Nat.mul_assoc t,Nat.mul_comm (t*2^i),Nat.mul_comm (2^i)] at hu
  have := Nat.mul_le_mul_left (2^k) he
  omega

theorem HarmonicFinite.sparse {P : Nat → Prop} (h : HarmonicFinite P) : ¬ UpperDensity P := by
  rintro ⟨d,_,hd⟩
  obtain ⟨m,hm,hc⟩ := h.tails (2*d)
  obtain ⟨X,hx,he⟩ := hd m
  have h₀ : ¬ X<2^0*m := by simp; omega
  have h₁ : X<2^X*m := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨i,_,hl,hu⟩ := crossing (P := fun j => X<2^j*m) h₀ h₁
  have ha := Nat.le_trans he (Nat.mul_le_mul_left d (tally_mono P 0 (Nat.le_of_lt hu)))
  have hb := hc (i+1)
  rw [dyadicCost,Nat.mul_zero,Nat.mul_assoc,Nat.mul_add,Nat.pow_succ',Nat.mul_assoc] at hb
  rw [Nat.pow_succ',Nat.mul_assoc] at ha
  omega

theorem harmonic_at_zero {P : Nat → Prop} (h : ∀ n, 0<n → ¬ P n) : HarmonicFinite P := by
  have one (n : Nat) : tally P 0 n ≤ 1 := by
    cases n with
    | zero => exact Nat.le_trans (tally_le _ _ _) (by decide)
    | succ n =>
      rw [Nat.add_comm n 1,tally_add,tally_zero (P := P) (s := 0+1) (n := n)
        (fun i _ => h _ (by omega))]
      exact tally_le _ _ _
  refine ⟨1,fun k => Nat.le_of_lt ?_⟩
  induction k with
  | zero => simp [dyadicCost]
  | succ k ih =>
    rw [dyadicCost,Nat.mul_zero,Nat.mul_one,Nat.one_mul,Nat.pow_succ']
    have := one (2*2^k)
    omega

end Collatz
