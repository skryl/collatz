import Collatz.Swap

/-!
A fragment has an integer affine offset. Split at a prefix of least slope.
The enclosing scale is the product of the binary modulus of the prefix
and the ternary modulus of the suffix. Equal sums of offsets force both
modular conditions, one on each side of exactly that split.
-/
namespace Collatz

theorem ones_mono (w : Nat) {a b : Nat} (h : a ≤ b) : ones w a ≤ ones w b := by
  have e := ones_add w a (b-a)
  rw [Nat.add_sub_of_le h] at e
  omega

def scaleAt (w k i : Nat) := 2^i * 3^(ones w k - ones w i)

theorem scale_product (w : Nat) {k i : Nat} (hi : i ≤ k) :
    scaleAt w k i * scaledSlope w k i = 2^k * 3^(ones w k) := by
  unfold scaleAt scaledSlope
  calc
    _ = (2^i * 2^(k-i)) * (3^(ones w k - ones w i) * 3^(ones w i)) := by ac_rfl
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le hi,
                    Nat.sub_add_cancel (ones_mono w hi)]

theorem max_scale (w k : Nat) :
    ∃ a ≤ k, ∀ i ≤ k, scaleAt w k i ≤ scaleAt w k a := by
  obtain ⟨a,ha,least⟩ := choose_min (scaledSlope w k) k
  refine ⟨a,ha,?_⟩
  intro i hi
  have p : 0 < scaledSlope w k a :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  apply Nat.le_of_mul_le_mul_right _ p
  rw [scale_product w ha, ← scale_product w hi]
  exact Nat.mul_le_mul_left _ (least i hi)

theorem scale_last (w k : Nat) : scaleAt w k k = 2^k := by simp [scaleAt]

theorem scale_next (w : Nat) {k i : Nat} (hi : i ≤ k) :
    scaleAt w (k+1) i = scaleAt w k i * 3^(bit w k) := by
  unfold scaleAt
  have h := ones_mono w hi
  rw [ones, show ones w k + bit w k - ones w i = ones w k-ones w i + bit w k by omega,
    Nat.pow_add, Nat.mul_assoc]

theorem offset_enclosure_aux {w k c L : Nat}
    (h : ∀ i ≤ k, scaleAt w k i * c ≤ L) :
    3*offset w k*c ≤ ones w k * L := by
  induction k generalizing c with
  | zero => simp [offset]
  | succ k ih =>
    have prev := ih (c := 3^(bit w k)*c) (by
      intro i hi
      rw [← Nat.mul_assoc, ← scale_next w hi]
      exact h i (by omega))
    have last := h k (Nat.le_succ k)
    rw [scale_next w (Nat.le_refl _), scale_last] at last
    rw [ones, offset]
    have bp : bit w k = 0 ∨ bit w k = 1 := Nat.mod_two_eq_zero_or_one _
    rcases bp with e|e
    · simpa only [e, Nat.pow_zero, Nat.zero_mul, Nat.add_zero, Nat.one_mul] using prev
    · rw [e, Nat.pow_one, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]
      rw [e, Nat.pow_one] at prev last
      calc
        _ = 3*offset w k*(3*c) + 2^k*3*c := by ac_rfl
        _ ≤ _ := Nat.add_le_add prev last

theorem offset_enclosure {w k a : Nat}
    (h : ∀ i ≤ k, scaleAt w k i ≤ scaleAt w k a) :
    2^k ≤ scaleAt w k a ∧ 3*offset w k ≤ ones w k * scaleAt w k a := by
  have x := h k (Nat.le_refl _)
  rw [scale_last] at x
  refine ⟨x, ?_⟩
  simpa using offset_enclosure_aux (w := w) (k := k) (c := 1)
    (L := scaleAt w k a) (fun i hi => by simpa using h i hi)

theorem fragment_split (w k : Nat) {a : Nat} (ha : a ≤ k) :
    let q := ones w k - ones w a
    ones (w/2^a) (k-a) = q ∧
    offset w k = 3^q * offset w a + 2^a * offset (w/2^a) (k-a) := by
  have g := ones_add w a (k-a)
  have f := offset_add w a (k-a)
  rw [Nat.add_sub_of_le ha] at f g
  have e : ones (w/2^a) (k-a) = ones w k - ones w a := by omega
  rw [e] at f
  exact ⟨e,f⟩

/-- For x and u the two prefix sums, y and v the two suffix sums. -/
theorem coprime_split {A B x y u v : Nat} (c : Nat.Coprime A B)
    (e : B*x+A*y = B*u+A*v) : x%A = u%A := by
  have aux {m n a b : Nat} (g : B*m+A*a = B*n+A*b) (h : m ≤ n) :
      m%A = n%A := by
    have d : A ∣ B*(n-m) := by
      rw [Nat.mul_sub, show B*n-B*m = A*a-A*b by omega]
      exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    obtain ⟨z,hz⟩ := c.dvd_of_dvd_mul_left d
    rw [← Nat.add_sub_of_le h, hz, Nat.add_mul_mod_self_left]
  rcases Nat.le_total x u with le|le
  · exact aux e le
  · exact (aux e.symm le).symm

theorem double_projection {a q x y u v : Nat}
    (e : 3^q*x+2^a*y = 3^q*u+2^a*v) :
    x % 2^a = u % 2^a ∧ y % 3^q = v % 3^q := by
  have h := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right q
  refine ⟨coprime_split h e, ?_⟩
  rw [Nat.add_comm, Nat.add_comm (3^q*u)] at e
  exact coprime_split h.symm e

/-- A single cut works for both the archimedean enclosure and the two
    congruences. Its width product always covers the binary input range. -/
theorem fragment_certificate (w k : Nat) :
    ∃ a ≤ k, ∃ q,
      ones (w/2^a) (k-a) = q ∧
      offset w k = 3^q * offset w a + 2^a * offset (w/2^a) (k-a) ∧
      2^k ≤ 2^a*3^q ∧ 3*offset w k ≤ ones w k * (2^a*3^q) := by
  obtain ⟨a,ha,h⟩ := max_scale w k
  obtain ⟨hq,eq⟩ := fragment_split w k ha
  exact ⟨a,ha,_,hq,eq,offset_enclosure h⟩

end Collatz
