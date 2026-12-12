import Collatz.CarryWords

/-!
# Cheap inverse blocks that return to the same unit class

Use the coordinate z at the positive root 3z+2. A block consists of
a cheapest length-n word and one of two return moves, chosen by a fair
bit. Each return costs at most twelve. The choice of word and return
depends only on z modulo q = 3^(n+1).
-/

namespace Collatz.Carry

noncomputable section
namespace Return


def radix (n : ℕ) := 3 ^ (n+1)

instance radix_neZero (n : ℕ) : NeZero (radix n) := ⟨by unfold radix; positivity⟩

theorem radix_ge (n : ℕ) : 3 ≤ radix n := by
  unfold radix
  exact Nat.le_self_pow (by omega) 3

/-- One label among the first six reaches class two from any unit. -/
theorem enter {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ e y : ℕ, 0 < e ∧ e ≤ 6 ∧ 2 ^ e * x = 3 * (3 * y + 2) + 1 := by
  have hmod := Nat.mod_mod_of_dvd x (show 3 ∣ 9 by decide)
  have hr : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
    omega
  rcases hr with h | h | h | h | h | h
  · exact ⟨4, 16 * (x/9) + 1, by decide, by decide, by norm_num; omega⟩
  · exact ⟨3, 8 * (x/9) + 1, by decide, by decide, by norm_num; omega⟩
  · exact ⟨2, 4 * (x/9) + 1, by decide, by decide, by norm_num; omega⟩
  · exact ⟨5, 32 * (x/9) + 17, by decide, by decide, by norm_num; omega⟩
  · exact ⟨6, 64 * (x/9) + 49, by decide, by decide, by norm_num; omega⟩
  · exact ⟨1, 2 * (x/9) + 1, by decide, by decide, by norm_num; omega⟩

def toll (n z : ℕ) := minCost n (3 * (z % 3^n) + 2) + 12

theorem toll_le (n z : ℕ) : toll n z ≤ 4 * n + 12 :=
  Nat.add_le_add_right (minCost_le_four n _) 12

theorem toll_mod (n z : ℕ) : toll n (z % radix n) = toll n z := by
  unfold toll radix
  rw [Nat.mod_mod_of_dvd z (pow_dvd_pow 3 (Nat.le_succ n))]

private theorem returns {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ f : Bool → ℕ, Function.Injective f ∧ ∀ b, 0 < f b ∧ f b ≤ 12 ∧
      ∃ y : ℕ, 2 ^ f b * x = 3 * (3 * y + 2) + 1 := by
  obtain ⟨e, y, he, h₆, h⟩ := enter hx
  refine ⟨(fun b => if b then e+6 else e), ?_, ?_⟩
  · intro a b hab
    cases a <;> cases b <;> simp_all
  · intro b
    cases b
    · exact ⟨he, by change e ≤ 12; omega, y, h⟩
    · change 0 < e+6 ∧ e+6 ≤ 12 ∧ _
      refine ⟨by omega, by omega, 64*y+49, ?_⟩
      change 2 ^ (e+6) * x = _
      rw [add_comm e, pow_add, mul_assoc, h]
      ring

private theorem local_pair (n z : ℕ) :
    ∃ f : Bool → List ℕ, Function.Injective f ∧ ∀ b,
      Positive (f b) ∧ (f b).length = n+1 ∧ (f b).sum ≤ toll n z ∧
      ∃ y : ℕ, 2 ^ (f b).sum * (3*z+2) = radix n * (3*y+2) + code (f b) := by
  obtain ⟨w, hw, hn, hs, x, hx, h⟩ :=
    code_of_within (within_minCost n (3*(z%3^n)+2) (by omega))
  let u := x + 3 * 2 ^ w.sum * (z / 3^n)
  have hu : u % 3 ≠ 0 := by
    dsimp [u]
    rw [mul_assoc 3]
    omega
  obtain ⟨f, hf, hh⟩ := returns hu
  refine ⟨fun b => w ++ [f b], ?_, ?_⟩
  · intro a b hab
    exact hf (by simpa using hab)
  intro b
  obtain ⟨hb, h₁₂, y, hy⟩ := hh b
  refine ⟨by simp [hb, hw], by simp [hn], ?_, y, ?_⟩
  · simp only [toll, List.sum_append, List.sum_singleton]
    omega
  have h' : 2 ^ w.sum * (3*z+2) = 3^n * u + code w := by
    unfold u
    have hmod := Nat.mod_add_div z (3^n)
    linear_combination h - 3 * 2 ^ w.sum * hmod
  rw [List.sum_append, List.sum_singleton, code_append, hn, List.sum_singleton,
    add_comm w.sum, pow_add, mul_assoc, h', radix, pow_succ]
  simp only [code_cons, List.sum_nil, code_nil, pow_zero, mul_zero, add_zero, mul_one]
  linear_combination 3 ^ n * hy

def word (n z : ℕ) : Bool → List ℕ := (local_pair n (z % radix n)).choose

theorem word_injective (n z : ℕ) : Function.Injective (word n z) :=
  (local_pair n (z % radix n)).choose_spec.1

theorem word_pos (n z : ℕ) (b : Bool) : Positive (word n z b) :=
  ((local_pair n (z % radix n)).choose_spec.2 b).1

theorem word_length (n z : ℕ) (b : Bool) : (word n z b).length = n+1 :=
  ((local_pair n (z % radix n)).choose_spec.2 b).2.1

theorem word_cost (n z : ℕ) (b : Bool) : (word n z b).sum ≤ toll n z :=
  ((local_pair n (z % radix n)).choose_spec.2 b).2.2.1.trans_eq (toll_mod n z)

private theorem word_exists (n z : ℕ) (b : Bool) :
    ∃ y, 2 ^ (word n z b).sum * (3*z+2) = radix n * (3*y+2) + code (word n z b) := by
  obtain ⟨v, hv⟩ := ((local_pair n (z % radix n)).choose_spec.2 b).2.2.2
  change 2 ^ (word n z b).sum * (3*(z%radix n)+2) = radix n * (3*v+2) + code (word n z b) at hv
  refine ⟨v + 2 ^ (word n z b).sum * (z / radix n), ?_⟩
  linear_combination hv - 3 * 2 ^ (word n z b).sum * (Nat.mod_add_div z (radix n))

def child (n z : ℕ) (b : Bool) : ℕ := (word_exists n z b).choose

theorem word_affine (n z : ℕ) (b : Bool) :
    2 ^ (word n z b).sum * (3*z+2) =
      radix n * (3*child n z b+2) + code (word n z b) :=
  (word_exists n z b).choose_spec

theorem word_add (n z t : ℕ) (b : Bool) :
    word n (z + radix n * t) b = word n z b := by
  exact congrArg (fun j => (local_pair n j).choose b) (Nat.add_mul_mod_self_left z (radix n) t)

theorem child_add (n z t : ℕ) (b : Bool) :
    child n (z + radix n * t) b = child n z b + 2 ^ (word n z b).sum * t := by
  have h := word_affine n (z + radix n * t) b
  rw [word_add] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < radix n * 3 by unfold radix; positivity)
  linear_combination word_affine n z b - h

end Return
end

end Collatz.Carry
