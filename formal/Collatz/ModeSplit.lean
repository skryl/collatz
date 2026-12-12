import Collatz.ModeLift

/-!
# Disintegration of the twisted shortcut transform

We index an additive frequency s by exp(-2πis). The transform on
a compatible lift is periodic in its input residue. This permits an
arbitrary cut, including either endpoint.
-/

namespace Collatz.Mode
open Finset Function ComplexConjugate
noncomputable section

theorem range_product {M : Type*} [AddCommMonoid M] (m n : ℕ) (f : ℕ → M) :
    (∑ y ∈ range (m*n), f y) =
      ∑ a ∈ range m, ∑ z ∈ range n, f (a+m*z) := by
  rw [sum_comm (s := range m)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [Nat.add_comm (m*n)]

theorem range_affine {M : Type*} [AddCommMonoid M] (j q a : ℕ) (f : ℕ → M)
    (hf : ∀ z, f (z+2^j) = f z) :
    (∑ z ∈ range (2^j), f (a+3^q*z)) = ∑ z ∈ range (2^j), f z := by
  have hh (z b : ℕ) : f (z+2^j*b) = f z := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]
  refine sum_bij (fun z _ => (a+3^q*z) % 2^j)
    (fun z _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos j))) ?_ ?_ ?_
  · intro x hx y hy he
    have h : a + 3^q*x ≡ a + 3^q*y [MOD 2^j] := he
    exact (Nat.ModEq.cancel_left_of_coprime (coprime j q)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) h)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  · intro y hy
    obtain ⟨z,hz,he⟩ := affine_cover j q a y (mem_range.mp hy)
    exact ⟨z,mem_range.mpr hz,he⟩
  · intro z _
    have hp (u : ℕ) := hh (u % 2^j) (u / 2^j)
    simp only [Nat.mod_add_div] at hp
    exact hp _

def atom (n p : ℕ) (t x : ℂ) (a : ℕ) : ℂ :=
  if oddInputs n a = p then (conj t)^(shortcut^[n] a) * x^a else 0

def F (n p : ℕ) (t x : ℂ) : ℂ :=
  ((2:ℂ)^n)⁻¹ * ∑ a ∈ range (2^n), atom n p t x a

theorem atom_add (n p a : ℕ) (t x : ℂ) (ht : ‖t‖ = 1) (hx : x^(2^n) = t^(3^p)) :
    atom n p t x (a+2^n) = atom n p t x a := by
  have hc : conj t * t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  have hh := shortcut_lift n a 1
  have ho := oddInputs_lift n a 1
  simp only [mul_one] at hh ho
  unfold atom
  rw [ho, hh]
  split
  · next h =>
    rw [h, pow_add, pow_add, hx, mul_mul_mul_comm, ← mul_pow, hc, one_pow, mul_one]
  · rfl

private theorem atom_cut {i j p q : ℕ} {a z : ℕ} {t x v : ℂ}
    (ha : oddInputs i a = q) (hq : q ≤ p) (hv : v^(3^q) = x^(2^i)) (hn : ‖v‖ = 1) :
    atom (i+j) p t x (a+2^i*z) =
       atom i q v x a * atom j (p-q) t v (shortcut^[i] a + 3^q*z) := by
  have ht : shortcut^[i+j] (a+2^i*z) = shortcut^[j] (shortcut^[i] a + 3^q*z) := by
    rw [Nat.add_comm i, iterate_add_apply, shortcut_lift, ha]
  have hc : conj v * v = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  unfold atom
  rw [oddInputs_add_steps, oddInputs_lift, shortcut_lift, ha, ht, ite_eq_left rfl]
  split
  · next h =>
    rw [ite_eq_left (by omega), pow_add x, pow_mul x, ← hv, pow_add v, pow_mul v]
    calc
      _ = ((conj v * v)^(shortcut^[i] a)) *
          ((conj t)^(shortcut^[j] (shortcut^[i] a + 3^q*z)) *
          (x^a * (v^(3^q))^z)) := by rw [hc, one_pow, one_mul]
      _ = _ := by rw [mul_pow]; ring
  · rw [ite_eq_right (by omega), mul_zero]

/-- Feasible numbers of odd moves before a cut. -/
def feasible (i j p : ℕ) : Finset ℕ :=
  (range (p+1)).filter fun q => q ≤ i ∧ p-q ≤ j

theorem odd_le (n a : ℕ) : oddInputs n a ≤ n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [oddInputs]
    specialize ih (shortcut a)
    omega

/-- Contribution of a prescribed subset of feasible first counts at one lift. -/
def part (i j p : ℕ) (t w x : ℂ) (A : Finset ℕ) : ℂ :=
  ∑ q ∈ A, F i q (lift j q (p-q) t w) x * F j (p-q) t (lift j q (p-q) t w)

theorem cut_id {i j p : ℕ} {t x : ℂ} (ht : ‖t‖ = 1) (hx : ‖x‖ = 1)
    (he : x^(2^(i+j)) = t^(3^p)) {q : ℕ} (hq : q ≤ p) :
    let v := lift j q (p-q) t (x^(2^i))
    v^(3^q) = x^(2^i) ∧ v^(2^j) = t^(3^(p-q)) ∧ ‖v‖ = 1 := by
  have hw : ‖x^(2^i)‖ = 1 := by rw [norm_pow, hx, one_pow]
  have he' : (x^(2^i))^(2^j) = t^(3^(q+(p-q))) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hq, he]
  exact ⟨(lift_spec hw ht he').1, (lift_spec hw ht he').2, norm_lift hw ht he'⟩

private theorem raw_split {i j p : ℕ} {t x : ℂ} (ht : ‖t‖ = 1) (hx : ‖x‖ = 1)
    (he : x^(2^(i+j)) = t^(3^p)) (a : ℕ) :
    (∑ z ∈ range (2^j), atom (i+j) p t x (a+2^i*z)) =
    ∑ q ∈ feasible i j p, atom i q (lift j q (p-q) t (x^(2^i))) x a *
      ∑ z ∈ range (2^j), atom j (p-q) t (lift j q (p-q) t (x^(2^i))) z := by
  by_cases h : oddInputs i a ∈ feasible i j p
  · rw [sum_eq_single_of_mem _ h]
    · have hq : oddInputs i a ≤ p := by
        have hh := mem_range.mp (mem_filter.mp h).1
        omega
      obtain ⟨hv,hu,hn⟩ := cut_id ht hx he hq
      rw [← range_affine j (oddInputs i a) (shortcut^[i] a) _
        (fun z => atom_add _ _ z _ _ ht hu), mul_sum]
      exact sum_congr rfl fun _ _ => atom_cut rfl hq hv hn
    · intro q _ hne
      rw [atom, ite_eq_right (Ne.symm hne), zero_mul]
  · have hh : p < oddInputs i a ∨ j < p-oddInputs i a := by
      simp only [feasible, mem_filter, mem_range] at h
      have := odd_le i a
      omega
    rw [sum_eq_zero, sum_eq_zero]
    · intro q hq
      have hn : oddInputs i a ≠ q := by rintro rfl; exact h hq
      rw [atom, ite_eq_right hn, zero_mul]
    · intro z _
      rw [atom, oddInputs_add_steps, oddInputs_lift, ite_eq_right]
      have := odd_le j (shortcut^[i] (a+2^i*z))
      omega

/-- Equation (3). The full coefficient at an arbitrary compatible lift
is the sum over the feasible prefix counts. -/
theorem split {i j p : ℕ} {t x : ℂ} (ht : ‖t‖ = 1) (hx : ‖x‖ = 1)
    (he : x^(2^(i+j)) = t^(3^p)) :
    F (i+j) p t x = part i j p t (x^(2^i)) x (feasible i j p) := by
  unfold part F
  rw [pow_add (2:ℕ), range_product]
  simp_rw [raw_split ht hx he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul, pow_add, mul_inv_rev]
  ring

end
end Collatz.Mode
