import Std

/-!
# Finite residue permutations

On residues modulo a number coprime to six, doubling and the odd affine map
are permutations. Their two compositions differ by one. Thus a nonempty set
closed under doubling and under taking affine preimages is the whole space.
-/

namespace Collatz

/-- An infinite sequence in a finite interval repeats a value. If the top
value occurs only once, apply induction to the tail beyond that occurrence. -/
theorem finite_repeat (q : Nat) (f : Nat → Nat) (h : ∀ n, f n < q) :
    ∃ i j, i < j ∧ f i = f j := by
  induction q generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (h 0))
  | succ q ih =>
    by_cases top : ∃ i, f i = q
    · obtain ⟨i, hi⟩ := top
      by_cases again : ∃ j, i < j ∧ f j = q
      · obtain ⟨j, hij, hj⟩ := again
        exact ⟨i, j, hij, hi.trans hj.symm⟩
      · have tail : ∀ n, f (i + 1 + n) < q := by
          intro n
          have bound := h (i + 1 + n)
          have ne : f (i + 1 + n) ≠ q := fun e => again ⟨_, by omega, e⟩
          omega
        obtain ⟨u, v, huv, he⟩ := ih _ tail
        exact ⟨i + 1 + u, i + 1 + v, by omega, he⟩
    · apply ih
      intro n
      have ne : f n ≠ q := fun e => top ⟨n, e⟩
      have := h n
      omega

private def iterate (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => f (iterate f a n)

/-- Cancel the common prefix of a repeated pair to return to the start. -/
private theorem period {q : Nat} (hq : 0 < q) (f : Nat → Nat)
    (inj : ∀ a b, f a % q = f b % q → a % q = b % q) (a : Nat) :
    ∃ n, iterate f a (n+1) % q = a % q := by
  obtain ⟨i, j, hij, he⟩ :=
    finite_repeat q (fun n => iterate f a n % q) (fun _ => Nat.mod_lt _ hq)
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨j, he.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (inj _ _ he)

private theorem cancel_affine {m q : Nat} (h : Nat.Coprime q m) (c a b : Nat)
    (he : (m*a + c) % q = (m*b + c) % q) : a % q = b % q := by
  have cancel (x y : Nat) (hy : y ≤ x) (e : (m*x + c) % q = (m*y + c) % q) :
      x % q = y % q := by
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
    rw [Nat.add_sub_add_right, ← Nat.mul_sub] at hd
    obtain ⟨k, hk⟩ := h.dvd_of_dvd_mul_left hd
    rw [← Nat.sub_add_cancel hy, hk, Nat.add_comm, Nat.add_mul_mod_self_left]
  rcases Nat.le_total a b with hab | hba
  · exact (cancel b a hab he.symm).symm
  · exact cancel a b hba he

private theorem cancel_double {q : Nat} (h2 : q % 2 = 1) (a b : Nat)
    (he : (2*a) % q = (2*b) % q) : a % q = b % q := by
  have h : Nat.Coprime q 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h2]
    decide
  exact cancel_affine h 0 a b he

/-- A positive exponent returning 2 to the multiplicative identity. -/
theorem two_period {q : Nat} (h2 : q % 2 = 1) :
    ∃ d : Nat, 0 < d ∧ 2^d % q = 1 % q := by
  obtain ⟨n, hn⟩ := period (by omega : 0 < q) (2 * ·) (cancel_double h2) 1
  have hp (k : Nat) : iterate (2 * ·) 1 k = 2^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate, ih, Nat.pow_succ']
  exact ⟨n + 1, by omega, by rwa [← hp]⟩

/-- The two closure conditions force translation by one, hence every residue. -/
theorem affine_full {q : Nat} (h2 : q % 2 = 1) (h3 : q % 3 ≠ 0)
    (P : Nat → Prop) (hc : ∀ a b, a % q = b % q → P a → P b)
    (hd : ∀ a, P a → P (2*a)) (ha : ∀ a, P (3*a+1) → P a)
    (hex : ∃ a, P a) : ∀ a, P a := by
  have hq : 0 < q := by omega
  have h : Nat.Coprime q 3 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with e | e <;> rw [e] <;> decide
  -- Closing in either direction around a finite cycle gives the converse.
  have halve (a : Nat) (ha₂ : P (2*a)) : P a := by
    obtain ⟨n, hn⟩ := period hq (2 * ·) (cancel_double h2) a
    apply hc _ _ hn
    clear hn
    induction n with
    | zero => exact ha₂
    | succ n ih => exact hd _ ih
  have affine (a : Nat) (hp : P a) : P (3*a+1) := by
    obtain ⟨n, hn⟩ := period hq (fun z => 3*z+1) (cancel_affine h 1) a
    have hiter := hc _ _ hn.symm hp
    clear hn
    induction n with
    | zero => exact hiter
    | succ n ih => exact ih (ha _ hiter)
  have next (r : Nat) (hr : P r) : P (r+1) := by
    -- Write r = 3(2a)+1 modulo q. Then r+1 = 2(3a+1) modulo q.
    obtain ⟨n, hn⟩ := period hq (fun z => 3*(2*z)+1)
      (fun a b e => cancel_double h2 a b (cancel_affine h 1 _ _ e)) r
    let a := iterate (fun z => 3*(2*z)+1) r n
    change (3*(2*a)+1) % q = r % q at hn
    have hp := halve a (ha _ (hc _ _ hn.symm hr))
    apply hc _ _ (Nat.add_mod_eq_add_mod_right 1 hn)
    rw [show 3*(2*a)+1+1 = 2*(3*a+1) by omega]
    exact hd _ (affine a hp)
  obtain ⟨s, hs⟩ := hex
  have advance (n : Nat) : P (s+n) := by
    induction n with
    | zero => exact hs
    | succ n ih => exact next _ ih
  intro a
  have le : s ≤ a + s*q := Nat.le_trans (Nat.le_mul_of_pos_right s hq) (by omega)
  have hit := advance (a + s*q - s)
  rw [Nat.add_sub_of_le le] at hit
  exact hc _ _ (Nat.add_mul_mod_self_right a s q) hit

end Collatz
