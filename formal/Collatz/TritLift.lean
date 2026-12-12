import Collatz.TritStep

/-!
# Square sums over all lifts of a six-trit residue
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


noncomputable def massSq (n x : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (3^n), (f (x+729*j))^2

theorem massSq_zero {f : ℕ → ℝ} {F : ℝ} (x : ℕ) (hf : 0 ≤ f x) (hf' : f x ≤ 1)
    (hF : 1 ≤ F) : massSq 0 x f ≤ F^2 * rate^0 := by
  simpa [massSq] using pow_le_pow_left₀ hf (hf'.trans hF) 2

theorem combine (n x : ℕ) (f g h : ℕ → ℝ) (a b F G H : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (ht : a*G + b*H ≤ F)
    (hf : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ a * g i + b * h i)
    (hg : massSq n x g ≤ G^2 * rate^n)
    (hh : massSq n x h ≤ H^2 * rate^n) :
    massSq n x f ≤ F^2 * rate^n := by
  have hr := rate_pos
  let S := range (3^n)
  let u := fun j => g (x+729*j)
  let v := fun j => h (x+729*j)
  have hcross : ∑ j ∈ S, u j * v j ≤ G*H*rate^n := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
    apply (sum_mul_sq_le_sq_mul_sq S u v).trans
    apply (mul_le_mul hg hh (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
    ring
  calc
    _ ≤ ∑ j ∈ S, (a*u j+b*v j)^2 :=
      sum_le_sum fun _ _ => pow_le_pow_left₀ (hf _) (hle _) _
    _ = a^2 * massSq n x g + b^2 * massSq n x h + 2*a*b * ∑ j ∈ S, u j*v j := by
      change _ = a^2 * (∑ j ∈ S, (u j)^2) + b^2 * (∑ j ∈ S, (v j)^2) + _
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ a^2 * (G^2 * rate^n) + b^2 * (H^2 * rate^n) + 2*a*b * (G*H*rate^n) := by
      gcongr
    _ = (a*G+b*H)^2 * rate^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _) (by positivity)

theorem massSq_double (n x : ℕ) (f : ℕ → ℝ)
    (h : ∀ i j, i ≡ j [MOD 3^(n+6)] → f i = f j) :
    massSq n x (fun i => f (2*i)) ≤ massSq n (2*x) f := by
  apply sum_le_sum_of_injOn (fun i => 2*i % 3^n)
  · intro i hi j hj he
    have hcop : Nat.Coprime (3^n) 2 := by simpa using (coprime 1 n).symm
    exact (Nat.ModEq.cancel_left_of_coprime hcop he).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro i _
    apply le_of_eq
    exact congrArg (fun y : ℝ => y^2) (h _ _ (by
      rw [show 2*(x+729*i) = 2*x + 729*(2*i) by ring,
        show 3^(n+6) = 729*3^n by rw [add_comm, pow_add]; rfl]
      exact ((Nat.mod_modEq _ _).symm.mul_left' _).add_left _))
  · exact fun _ _ _ => sq_nonneg _

theorem sum_grid (w z : ℕ) (hw : 0 < w) (f : ℕ → ℝ) :
    ∑ j ∈ range (w*z), f j = ∑ i ∈ range w, ∑ j ∈ range z, f (i+w*j) := by
  rw [← sum_product' ]
  symm
  refine sum_bij (fun a _ => a.1 + w*a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    apply mem_range.mpr
    calc
      _ < w + w*a.2 := Nat.add_lt_add_right (mem_range.mp hi) _
      _ = w*(a.2+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.mp hj)
  · intro a ha b hb he
    have ea := mem_range.mp (mem_product.mp ha).1
    have eb := mem_range.mp (mem_product.mp hb).1
    have e := congrArg (fun y => y % w) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ea, Nat.mod_eq_of_lt eb] at e
    rw [e] at he
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel he))
  · intro i hi
    refine ⟨(i%w,i/w), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ?_)⟩, Nat.mod_add_div i w⟩
    rw [mul_comm]
    exact mem_range.mp hi

theorem massSq_step (n x : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (3^(n+1)), (f (x+243*j))^2) =
      massSq n x f + massSq n (x+243) f + massSq n (x+486) f := by
  rw [pow_succ', sum_grid _ _ (by decide)]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  unfold massSq
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    apply sum_congr rfl <;> intro i _ <;> congr 2 <;> omega

end Collatz.Trit
