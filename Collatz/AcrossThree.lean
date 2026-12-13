import Collatz.Resampling
import Collatz.Outliers

/-!
# Comparing nearby powers of three

An invariant color S has an inner approximation P containing every
consecutive pair of true S labels. Outside a marked set E at even
starts, the two binary children copy P. This gives a one-sided
comparison of P along a geometric progression of slope three.
-/
namespace Collatz

structure CopiedColor (S P E : Nat → Prop) : Prop where
  inv : Invariant S
  inner : ∀ n, P n → S n
  pair : ∀ n, S n → S (n+1) → P n
  copies : CopiesExcept P E

theorem quiet_interval {P E : Nat → Prop} {r z n : Nat} (h : ¬ Nearby (Fault P E) r z)
    (hl : z≤n) (hu : n<z+r) : (P n ↔ P z) ∧ ¬ E (2*n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hc : tally (Changes P) z r = 0 :=
    tally_zero (fun j hj e => h ⟨j,hj,.inl e⟩)
  exact ⟨constant_color hc (by omega),fun e => h ⟨i,by omega,.inr e⟩⟩

/-- At each i = 2 mod 4 the two ordinary inputs 2i and 2i+1
have the same color as the shortcut target 3i+2. -/
theorem Invariant.merge_at_two {S : Nat → Prop} (hs : Invariant S) {i : Nat}
    (hi : i%4=2) (h : S (3*i+2)) : S (2*i) ∧ S (2*i+1) := by
  have ho : S (2*i+1) := by
    rw [← hs.steps_all 2 (2*i+1),steps_odd]
    exact h
  have he : steps 3 (2*i)=steps 3 (2*i+1) := by
    simp only [steps,step_double,step_odd]
    rw [show i=2*(2*(i/4)+1) by omega,step_double,step_odd]
    rw [show 3*(2*(2*(2*(i/4)+1))+1)+1=2*(2*(3*(2*(i/4)+1)+1)) by omega,
      step_double, step_double]
  rw [← hs.steps_all 3 (2*i),he,hs.steps_all]
  exact ⟨ho,ho⟩

theorem CopiedColor.third {P E S : Nat → Prop} (hp : CopiedColor S P E)
    {r z w : Nat} (hr : 12≤r) (hl : 3*z≤w) (hu : w≤3*z+2)
    (hz : ¬ Nearby (Fault P E) r z) (hw : ¬ Nearby (Fault P E) r w) (h : P w) : P z := by
  let i := z+(2+4-z%4)%4
  have hi : z≤i ∧ i≤z+3 ∧ i%4=2 := by unfold i; omega
  have hi' := quiet_interval (n := 3*i+2) hw (by omega) (by omega)
  have hu' := hp.inv.merge_at_two hi.2.2 (hp.inner _ (hi'.1.mpr h))
  obtain ⟨ht,he⟩ := quiet_interval hz hi.1 (by omega)
  exact ht.mp ((hp.copies i he).1.mp (hp.pair _ hu'.1 hu'.2))

def scaled (B n j : Nat) := 3^j*n/B

theorem scaled_step {B : Nat} (hb : 0<B) (n j : Nat) :
    3*scaled B n j≤scaled B n (j+1) ∧ scaled B n (j+1)≤3*scaled B n j+2 := by
  unfold scaled
  rw [Nat.pow_succ',Nat.mul_assoc]
  have h := Nat.mod_add_div (3^j*n) B
  have g := Nat.mod_lt (3^j*n) hb
  constructor
  · rw [Nat.le_div_iff_mul_le hb,Nat.mul_assoc,Nat.mul_comm _ B]
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hb,Nat.succ_mul (3*(3^j*n/B)+2),Nat.add_mul,Nat.mul_assoc 3 (3^j*n/B),
      Nat.mul_comm (3^j*n/B) B]
    omega

theorem CopiedColor.descend {P E S : Nat → Prop} (hp : CopiedColor S P E)
    {r B n j k : Nat} (hr : 12≤r) (hb : 0<B) (hj : j≤k)
    (h : ∀ i, j≤i → i≤k → ¬ Nearby (Fault P E) r (scaled B n i))
    (e : P (scaled B n k)) : P (scaled B n j) := by
  induction k with
  | zero => rwa [show j=0 by omega]
  | succ k ih =>
    by_cases he : j=k+1
    · rwa [he]
    obtain ⟨hl,hu⟩ := scaled_step hb n k
    exact ih (by omega) (fun i hi hh => h i hi (by omega))
      (hp.third hr hl hu (h k (by omega) (by omega)) (h (k+1) (by omega) (by omega)) e)

end Collatz
