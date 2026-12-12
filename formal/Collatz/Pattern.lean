import Collatz.Parity

/-!
# Alternating pairs and an excluded word for invariant labels
-/

namespace Collatz.Pattern

variable {α : Type*} {f : ℕ → α}

def entry (f : ℕ → α) (m j : ℕ) := f (3^j * m - 1)

private theorem odd_pair (hf : ∀ n, f (shortcut n) = f n) (y : ℕ) (hy : y % 4 = 3) :
    f (y - 1) = f (3*y - 1) := by
  let k := y / 4
  have e : y = 4*k+3 := by unfold k; omega
  have h (z : ℕ) : f (shortcut (shortcut z)) = f z := by rw [hf, hf]
  rw [← h (y-1), ← h (3*y-1)]
  congr 1
  rw [show y-1 = 2*(2*k+1) by omega, show 3*y-1 = 2*(2*(3*k+2)) by omega,
    shortcut_even, shortcut_even, shortcut_odd, shortcut_even]

private theorem twice_entry (hf : ∀ n, f (shortcut n) = f n)
    (m j : ℕ) (hm : 0 < m) : entry f (2*m) j = entry f m (j+1) := by
  unfold entry
  rw [pow_succ', mul_assoc, mul_left_comm (3^j) 2, ← hf (2*(3^j*m)-1)]
  have hp : 0 < 3^j*m := Nat.mul_pos (by positivity) hm
  congr 1
  unfold shortcut
  split <;> omega

/-- For a fixed column one of the two parities of edges consists
entirely of equal labels. -/
theorem alternating (hf : ∀ n, f (shortcut n) = f n) (m : ℕ) (hm : 0 < m) :
    (∀ j, entry f m (2*j) = entry f m (2*j+1)) ∨
    (∀ j, entry f m (2*j+1) = entry f m (2*j+2)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 2*k := ⟨m/2, by omega⟩
      have hp : 0 < k := by omega
      rcases ih k (by omega) hp with h | h
      · right
        intro j
        rw [hk, twice_entry hf k _ hp, twice_entry hf k _ hp,
          show 2*j+1+1 = 2*(j+1) by omega]
        exact h (j+1)
      · left
        intro j
        rw [hk, twice_entry hf k _ hp, twice_entry hf k _ hp]
        exact h j
    have ev (j : ℕ) : 3^(2*j) % 4 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    by_cases h : m % 4 = 3
    · left
      intro j
      unfold entry
      rw [pow_succ', mul_assoc]
      apply odd_pair hf
      rw [Nat.mul_mod, ev, h]
    · right
      intro j
      unfold entry
      rw [pow_succ' 3 (2*j+1), mul_assoc]
      apply odd_pair hf
      rw [pow_succ, Nat.mul_mod, Nat.mul_mod (3^(2*j)) 3, ev, show m % 4 = 1 by omega]

private theorem step_iter (hf : ∀ n, f (shortcut n) = f n) (s x : ℕ) :
    f (shortcut^[s] x) = f x := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', hf, ih]

/-- No isolated label at 8k+6 between its two neighbors. -/
theorem paired8 (hf : ∀ n, f (shortcut n) = f n) (k : ℕ) :
    f (8*k+5) = f (8*k+6) ∨ f (8*k+6) = f (8*k+7) := by
  have e (i : ℕ) : f (8*k+i) =
      f (shortcut^[3] i + 3 ^ oddInputs 3 i * k) := by
    rw [Nat.add_comm, ← step_iter hf 3, ← shortcut_lift]
    rfl
  rw [e 5, e 6, e 7]
  change f (2+3*k) = f (8+9*k) ∨ f (8+9*k) = f (26+27*k)
  rcases alternating hf (3*k+3) (by omega) with h | h
  · left
    have hp := h 0
    norm_num [entry] at hp
    convert hp using 2 <;> omega
  · right
    have hp := h 0
    norm_num [entry] at hp
    convert hp using 2 <;> omega

private def same (x y : ℕ) : Prop :=
  oddInputs 4 x = oddInputs 4 y ∧ shortcut^[4] x = shortcut^[4] y

private instance (x y : ℕ) : Decidable (same x y) := by unfold same; infer_instance

private theorem row4 (r : Fin 16) :
    r.val % 8 = 2 ∨ r.val % 8 = 5 ∨
    same (r.val+1) r.val ∨ same (r.val+1) (r.val+2) ∨
    same (r.val+1) (r.val+3) ∨ same (r.val+4) (r.val+2) ∨
    same (r.val+4) (r.val+3) ∨ same (r.val+4) (r.val+5) := by
  revert r
  decide

private theorem same_label (hf : ∀ n, f (shortcut n) = f n) (k : ℕ)
    {i j : ℕ} (h : same i j) : f (16*k+i) = f (16*k+j) := by
  have e (r : ℕ) : f (16*k+r) =
      f (shortcut^[4] r + 3 ^ oddInputs 4 r * k) := by
    rw [Nat.add_comm, ← step_iter hf 4, ← shortcut_lift]
    rfl
  rw [e i, e j, h.1, h.2]

/-- The word a,b,a,a,b,a can occur only when a=b. -/
theorem six (hf : ∀ n, f (shortcut n) = f n) (n : ℕ) {a b : α}
    (h0 : f n = a) (h1 : f (n+1) = b) (h2 : f (n+2) = a)
    (h3 : f (n+3) = a) (h4 : f (n+4) = b) (h5 : f (n+5) = a) : a = b := by
  let r : Fin 16 := ⟨n%16, by omega⟩
  have hr : r.val = n%16 := rfl
  rcases row4 r with e | e | e | e | e | e | e | e
  · have ht := paired8 hf (n/8)
    rw [show 8*(n/8)+5 = n+3 by omega, show 8*(n/8)+6 = n+4 by omega,
        show 8*(n/8)+7 = n+5 by omega, h3, h4, h5] at ht
    exact ht.elim id Eq.symm
  · have ht := paired8 hf (n/8)
    rw [show 8*(n/8)+5 = n by omega, show 8*(n/8)+6 = n+1 by omega,
        show 8*(n/8)+7 = n+2 by omega, h0, h1, h2] at ht
    exact ht.elim id Eq.symm
  all_goals
    have ht := same_label hf (n/16) e
    simp only [← Nat.add_assoc, show 16*(n/16)+r.val = n by omega,
      h0, h1, h2, h3, h4, h5] at ht
    exact ht.symm

/-- A point after the fixed lower bits of an anchor plus offset. -/
def point (t r i : ℕ) : ℕ × ℕ :=
  (oddInputs t (r+i), shortcut^[t] (r+i))

def move (u : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  (u.1+j, 3^j*(u.2+1)-1)

private def value (u : ℕ × ℕ) (z : ℕ) : ℕ := u.2 + 3^u.1*z

private theorem move_value (f : ℕ → α) (u : ℕ × ℕ) (j z : ℕ) :
    f (value (move u j) z) = entry f (value u z + 1) j := by
  unfold value move entry
  simp only [pow_add]
  congr 1
  have hp : 0 < 3^j * (u.2+1) := by positivity
  rw [Nat.add_right_comm u.2, mul_add (3^j) (u.2+1), mul_comm (3^u.1) (3^j), mul_assoc]
  omega

private theorem label_value (hf : ∀ n, f (shortcut n) = f n)
    {t n r z : ℕ} (hn : n = r + 2^t*z) (i : ℕ) :
    f (n+i) = f (value (point t r i) z) := by
  unfold value point
  simp only
  rw [← shortcut_lift, ← step_iter hf t (n+i), hn, Nat.add_right_comm r]

/-- The two tests in a row of the finite pattern sieve. -/
structure Compatible (t r : ℕ) (w : ℕ → α) : Prop where
  equal : ∀ i j, point t r i = point t r j → w i = w j
  column : ∀ i j k l b,
    point t r j = move (point t r i) 1 →
    point t r k = move (point t r i) (2*b+1) →
    point t r l = move (point t r i) (2*b+2) →
    w i = w j ∨ w k = w l

theorem compatible (hf : ∀ n, f (shortcut n) = f n) {t n r z : ℕ}
    (hn : n = r + 2^t*z) : Compatible t r (fun i => f (n+i)) := by
  constructor
  · intro i j e
    exact (label_value hf hn i).trans <| by rw [e, ← label_value hf hn]
  · intro i j k l b ej ek el
    simp only [label_value hf hn, ej, ek, el, move_value]
    rcases alternating hf (value (point t r i) z + 1) (by omega) with h|h
    · left
      simpa [entry] using h 0
    · exact Or.inr (h b)

end Collatz.Pattern
