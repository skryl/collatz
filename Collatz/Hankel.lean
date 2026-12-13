import Collatz.Sums
import Collatz.Boundary

/-!
The arithmetic step in the recurrence criterion, notes/Hankel.md.
A monic recurrence is stored from its constant coefficient upward,
with an implicit final coefficient one. All computations use integers.
-/
namespace Collatz

def evenPower (n : Nat) : Nat → Int
  | 0 => 1
  | j+1 => if orbit n j % 2 = 0 then 3*evenPower n j else evenPower n j

def weightedHeight (n j : Nat) : Int := (orbit n j : Int) * evenPower n j

def monicRow : List Int → (Nat → Int) → Nat → Int
  | [], f, j => f j
  | a::c, f, j => a*f j + monicRow c f (j+1)

theorem evenPower_odd (n j : Nat) : evenPower n j % 2 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [evenPower]
    split <;> omega

theorem evenPower_pos (n j : Nat) : 0 < evenPower n j := by
  induction j with
  | zero => simp [evenPower]
  | succ j ih =>
    rw [evenPower]
    split <;> omega

theorem weighted_step (n j : Nat) :
    4*weightedHeight n (j+1) =
      6*weightedHeight n j + 3*evenPower n j - evenPower n (j+1) := by
  unfold weightedHeight
  change 4*((step (orbit n j) : Int)*_) = _
  rw [evenPower]
  split
  · rename_i even
    have e : 2*(step (orbit n j) : Int) = orbit n j := by
      simp [step, even]
      omega
    have d := congrArg (fun a => a*evenPower n j) e
    simp only [Int.mul_assoc] at d
    rw [Int.mul_left_comm (step (orbit n j) : Int) 3]
    omega
  · rename_i odd
    have e : 2*(step (orbit n j) : Int) = 3*(orbit n j : Int)+1 := by
      simp [step, odd]
      omega
    have d := congrArg (fun a => a*evenPower n j) e
    simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at d
    omega

theorem row_step (c : List Int) (n j : Nat) :
    4*monicRow c (weightedHeight n) (j+1) =
    6*monicRow c (weightedHeight n) j +
    3*monicRow c (evenPower n) j - monicRow c (evenPower n) (j+1) := by
  induction c generalizing j with
  | nil => exact weighted_step n j
  | cons a c ih =>
    have h := congrArg (fun b => a*b) (weighted_step n j)
    simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm a 4, Int.mul_left_comm a 6,
      Int.mul_left_comm a 3] at h
    simp only [monicRow]
    have := ih (j+1)
    omega

theorem row_power {c : List Int} {n t : Nat}
    (h : ∀ j ≤ t, monicRow c (evenPower n) j = 0) :
    (2:Int)^t * monicRow c (weightedHeight n) t =
    (3:Int)^t * monicRow c (weightedHeight n) 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := row_step c n t
    rw [h t (by omega), h (t+1) (by omega)] at e
    have r : 2*monicRow c (weightedHeight n) (t+1) =
        3*monicRow c (weightedHeight n) t := by omega
    rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc, r,
        Int.mul_left_comm _ 3, ih (fun j hj => h j (by omega))]
    ac_rfl

theorem row_start {c : List Int} {n t : Nat}
    (h : ∀ j ≤ t, monicRow c (evenPower n) j = 0)
    (small : (monicRow c (weightedHeight n) 0).natAbs < 2^t) :
    monicRow c (weightedHeight n) 0 = 0 := by
  have d : (2:Int)^t ∣ (3:Int)^t * monicRow c (weightedHeight n) 0 :=
    ⟨_,(row_power h).symm⟩
  have f := Int.natAbs_dvd_natAbs.mpr (cancel_ternary d)
  rw [Int.natAbs_pow] at f
  change 2^t ∣ _ at f
  by_cases z : monicRow c (weightedHeight n) 0 = 0
  · exact z
  · have := Nat.le_of_dvd (show 0 < (monicRow c (weightedHeight n) 0).natAbs by omega) f
    omega

theorem row_difference (c : List Int) (f g : Nat → Int) (j : Nat)
    (h : ∀ i, j ≤ i → i < j+c.length → f i = g i) :
    monicRow c f j - monicRow c g j = f (j+c.length) - g (j+c.length) := by
  induction c generalizing j with
  | nil => rfl
  | cons a c ih =>
    rw [List.length_cons] at h ⊢
    have b := ih (j+1) (fun i hi lt => h i (by omega) (by omega))
    rw [show j+1+c.length = j+(c.length+1) by omega] at b
    rw [monicRow, monicRow, h j (by omega) (by omega)]
    omega

theorem evenPower_choice (n j : Nat) :
    evenPower n (j+1) = evenPower n j ∨ evenPower n (j+1) = 3*evenPower n j := by
  rw [evenPower]
  split <;> simp

theorem row_predict {n : Nat} {f : Nat → Int} {c : List Int} {j : Nat}
    (hp : ∀ i, f (i+1) = f i ∨ f (i+1) = 3*f i)
    (pred : monicRow c f (j+1) = 0)
    (hy : monicRow c (evenPower n) j = 0)
    (hx : monicRow c (weightedHeight n) j = 0)
    (h : ∀ i ≤ j+c.length, evenPower n i = f i) :
    evenPower n (j+c.length+1) = f (j+c.length+1) := by
  have e := row_step c n j
  have d := row_difference c (evenPower n) f (j+1)
    (fun i _ hi => h i (by omega))
  rw [show j+1+c.length = j+c.length+1 by omega] at d
  have a := hp (j+c.length)
  have b := h (j+c.length) (by omega)
  have u := evenPower_odd n (j+c.length)
  have v := evenPower_choice n (j+c.length)
  omega

theorem row_agree {c : List Int} {f g : Nat → Int} {j : Nat}
    (h : ∀ i ≤ j+c.length, f i = g i) :
    monicRow c f j = monicRow c g j := by
  have := row_difference c f g j (fun i _ hi => h i (by omega))
  rw [h _ (by omega)] at this
  omega

theorem row_extends {n t : Nat} {f : Nat → Int} {c : List Int}
    (hp : ∀ i, f (i+1) = f i ∨ f (i+1) = 3*f i)
    (pred : ∀ j, monicRow c f j = 0)
    (known : ∀ i ≤ t+c.length, evenPower n i = f i)
    (small : (monicRow c (weightedHeight n) 0).natAbs < 2^t) :
    ∀ i, evenPower n i = f i := by
  have start := row_start (c := c) (n := n) (t := t)
    (fun j hj => (row_agree (fun i hi => known i (by omega))).trans (pred j)) small
  have aux (j : Nat) : monicRow c (weightedHeight n) j = 0 ∧
      ∀ i ≤ j+c.length, evenPower n i = f i := by
    induction j with
    | zero => exact ⟨start, fun i h => known i (by omega)⟩
    | succ j ih =>
      have hy := (row_agree (c := c) (j := j) ih.2).trans (pred j)
      have last := row_predict hp (pred (j+1)) hy ih.1 ih.2
      have next : ∀ i ≤ j+1+c.length, evenPower n i = f i := by
        intro i hi
        rcases (show i ≤ j+c.length ∨ i = j+c.length+1 by omega) with le|eq
        · exact ih.2 i le
        · exact eq ▸ last
      have hy' := (row_agree (c := c) (j := j+1) next).trans (pred (j+1))
      have e := row_step c n j
      exact ⟨by omega, next⟩
  exact fun i => (aux i).2 i (by omega)

theorem scale_period_returns {n p : Nat}
    (h : ∀ j, evenPower n (p+j) = evenPower n p * evenPower n j) :
    orbit n p = n := by
  have parity (j : Nat) : orbit (orbit n p) j % 2 = orbit n j % 2 := by
    rw [orbit, ← run_add]
    have a := h (j+1)
    rw [← Nat.add_assoc, evenPower, evenPower, h j] at a
    have hn := Int.mul_pos (evenPower_pos n p) (evenPower_pos n j)
    simp only [orbit] at a ⊢
    split at a <;> split at a
    · omega
    · omega
    · rw [Int.mul_left_comm _ 3] at a
      omega
    · omega
  have eq (k : Nat) : code (orbit n p) k = code n k := by
    induction k with
    | zero => rfl
    | succ j ih => rw [code, code, ih, parity j]
  let k := orbit n p + n
  have hk : k < 2^k := Nat.lt_two_pow_self
  have e := (code_eq_iff _ _ _).mp (eq k)
  rw [Nat.mod_eq_of_lt (show orbit n p < 2^k by omega),
      Nat.mod_eq_of_lt (show n < 2^k by omega)] at e
  exact e

theorem recurrence_returns {n t p : Nat} {f : Nat → Int} {c : List Int}
    (hp : ∀ i, f (i+1) = f i ∨ f (i+1) = 3*f i)
    (pred : ∀ j, monicRow c f j = 0)
    (known : ∀ i ≤ t+c.length, evenPower n i = f i)
    (small : (monicRow c (weightedHeight n) 0).natAbs < 2^t)
    (period : ∀ j, f (p+j) = f p * f j) : orbit n p = n := by
  have e := row_extends hp pred known small
  apply scale_period_returns
  intro j
  rw [e, e, e, period]

end Collatz
