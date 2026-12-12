import Std

/-! The exact mean of the affine intercept for uniformly weighted shortcut
Collatz parity words. All denominators are cleared, so only natural arithmetic
is required. -/
namespace CollatzParityInterceptMean

/-- Append one chronological parity bit, with true denoting an odd step. -/
inductive Word : Nat → Type
  | empty : Word 0
  | snoc {k : Nat} (prior : Word k) (odd : Bool) : Word (k+1)

def sumWords : (k : Nat) → (Word k → Nat) → Nat
  | 0, f => f .empty
  | k+1, f => sumWords k (fun w => f (.snoc w false)) +
                sumWords k (fun w => f (.snoc w true))

/-- 2^k times the intercept after the k bits of the word. -/
def numerator : {k : Nat} → Word k → Nat
  | _, .empty => 0
  | _, .snoc (k := k) w odd => if odd then 3*numerator w + 2^k else numerator w

def oddCount : {k : Nat} → Word k → Nat
  | _, .empty => 0
  | _, .snoc w odd => oddCount w + if odd then 1 else 0

private theorem sum_affine (k a b : Nat) (f : Word k → Nat) :
    sumWords k (fun w => a*f w+b) = a*sumWords k f + 2^k*b := by
  induction k with
  | zero => simp [sumWords]
  | succ k ih =>
    change sumWords k (fun w => a*f (.snoc w false)+b) +
        sumWords k (fun w => a*f (.snoc w true)+b) =
      a*(sumWords k (fun w => f (.snoc w false))+sumWords k (fun w => f (.snoc w true))) +
      2^(k+1)*b
    rw [ih,ih,Nat.mul_add,Nat.pow_succ]
    have h : 2^k*2*b = 2*(2^k*b) := by ac_rfl
    omega

theorem count_words (k : Nat) : sumWords k (fun _ => 1) = 2^k := by
  simpa using sum_affine k 0 1 (fun _ => 0)

theorem total_step (k : Nat) :
    sumWords (k+1) numerator = 4*sumWords k numerator + 4^k := by
  change sumWords k numerator + sumWords k (fun w => 3*numerator w + 2^k) = _
  rw [sum_affine]
  have h : 2^k*2^k=4^k := (Nat.mul_pow 2 2 k).symm
  omega

/-- Each of the 2^k words has weight 2^(−k), and has intercept
numerator / 2^k. Thus its mean intercept is exactly k/4. -/
theorem intercept_mean (k : Nat) : 4*sumWords k numerator = k*4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      4*sumWords (k+1) numerator = 4*(4*sumWords k numerator + 4^k) := by rw [total_step]
      _ = 4*(k*4^k) + 4*4^k := by rw [Nat.mul_add,ih]
      _ = (k+1)*4^(k+1) := by
        rw [Nat.pow_succ, Nat.succ_mul k]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def step (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2

def state : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => step (state k n)

def parityWord : (k : Nat) → Nat → Word k
  | 0, _ => .empty
  | k+1, n => .snoc (parityWord k n) (state k n % 2 != 0)

/-- The intercept identity on an actual orbit with its observed parities. -/
theorem affine_on_orbit (k n : Nat) :
    2^k * state k n = 3^(oddCount (parityWord k n))*n + numerator (parityWord k n) := by
  induction k with
  | zero => simp [state,parityWord,oddCount,numerator]
  | succ k ih =>
    have hs (v : Nat) : 2^(k+1)*v = 2^k*(2*v) := by rw [Nat.pow_succ, Nat.mul_assoc]
    by_cases h : state k n % 2 = 0
    · simp only [parityWord, h, bne_self_eq_false, oddCount, Bool.false_eq_true, if_false,
        Nat.add_zero, numerator, state, hs]
      have he : 2*step (state k n) = state k n := by simp [step,h]; omega
      rw [he,ih]
    · have ho : (state k n % 2 != 0) = true := by simpa only [bne_iff_ne] using h
      have he : 2*step (state k n) = 3*state k n+1 := by simp [step,h]; omega
      simp only [parityWord, ho, oddCount, if_true, numerator, state, hs, he]
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]
      have hleft : 2^k*(3*state k n) = 3*(2^k*state k n) := by ac_rfl
      have hright : 3^oddCount (parityWord k n)*3*n =
          3*(3^oddCount (parityWord k n)*n) := by ac_rfl
      rw [hleft,ih,Nat.mul_add,hright]
      omega

/-- Verify the slope bound on every suffix by reading the word back from its
end. The external multiplier starts at p/d and is updated at each bit. -/
def suffixBound : {k : Nat} → Word k → Nat → Nat → Prop
  | _, .empty, p, d => p ≤ d
  | _, .snoc w odd, p, d =>
      p ≤ d ∧ suffixBound w ((if odd then 3 else 1)*p) (2*d)

private theorem suffix_intercept {k : Nat} (w : Word k) (p d : Nat)
    (h : suffixBound w p d) : 2*p*numerator w ≤ k*d*2^k := by
  induction w generalizing p d with
  | empty => simp [numerator]
  | @snoc k w e ih =>
    obtain ⟨hpd,hu⟩ := h
    have last := Nat.mul_le_mul_right (2*2^k) hpd
    have right : (k+1)*d*2^(k+1) = k*(2*d)*2^k + d*(2*2^k) := by
      rw [Nat.succ_mul,Nat.add_mul,Nat.pow_succ]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [right]
    cases e with
    | false =>
      simp at hu
      exact Nat.le_trans (ih p (2*d) hu) (Nat.le_add_right ..)
    | true =>
      simp only [if_true] at hu
      change 2*p*(3*numerator w + 2^k) ≤ _
      rw [Nat.mul_add]
      have h₁ : 2*p*(3*numerator w) = 2*(3*p)*numerator w := by ac_rfl
      have h₂ : 2*p*2^k = p*(2*2^k) := by ac_rfl
      rw [h₁,h₂]
      exact Nat.add_le_add (ih (3*p) (2*d) hu) last

/-- If every suffix multiplier is at most one, the intercept is at most k/2. -/
theorem intercept_at_suffix_minimum {k : Nat} (w : Word k)
    (h : suffixBound w 1 1) : 2*numerator w ≤ k*2^k := by
  simpa using suffix_intercept w 1 1 h

/-- Number of odd steps in the first j steps (capped at the whole word). -/
def initialOdds : {k : Nat} → Word k → Nat → Nat
  | _, .empty, _ => 0
  | _, .snoc (k := k) w odd, j =>
      if j ≤ k then initialOdds w j else oddCount (.snoc w odd)

private theorem initial_self {k : Nat} (w : Word k) : initialOdds w k = oddCount w := by
  cases w with
  | empty => rfl
  | @snoc k w e => simp [initialOdds, show ¬ k+1 ≤ k by omega]

/-- The final multiplier p/d times the total slope is no greater than the
slope up to any prefix j. The expression is written with denominators cleared. -/
def recordFrom {k : Nat} (w : Word k) (p d : Nat) : Prop :=
  ∀ j, j ≤ k → p*3^(oddCount w)*2^j ≤ d*3^(initialOdds w j)*2^k

private theorem record_ratio {k : Nat} {w : Word k} {p d : Nat}
    (h : recordFrom w p d) : p ≤ d := by
  have ht := h k (Nat.le_refl _)
  rw [initial_self, Nat.mul_assoc, Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

private theorem record_suffix {k : Nat} (w : Word k) (p d : Nat)
    (h : recordFrom w p d) : suffixBound w p d := by
  induction w generalizing p d with
  | empty => exact record_ratio h
  | @snoc k w odd ih =>
    refine ⟨record_ratio h, ?_⟩
    have previous : recordFrom w ((if odd then 3 else 1)*p) (2*d) := by
      intro j hj
      have ht := h j (by omega)
      simp only [initialOdds, hj, if_true, oddCount] at ht
      rw [Nat.pow_succ 2 k, Nat.pow_add] at ht
      cases odd <;> simp only [if_true, Bool.false_eq_true, if_false, Nat.pow_zero, Nat.pow_one,
        Nat.mul_one, Nat.one_mul] at *
      all_goals simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht
    exact ih _ _ previous

/-- Record-low slope relative to all earlier prefixes implies F ≤ k/2. -/
theorem intercept_at_record {k : Nat} (w : Word k) (h : recordFrom w 1 1) :
    2*numerator w ≤ k*2^k := intercept_at_suffix_minimum w (record_suffix w 1 1 h)

private theorem suffix_ratio {k : Nat} {w : Word k} {p d : Nat}
    (h : suffixBound w p d) : p ≤ d := by
  cases w with
  | empty => exact h
  | snoc _ _ => exact h.1

/-- An odd affine addition has suffix multiplier at most 2/3 at a record,
since the suffix including that odd step also has multiplier at most 1. -/
private theorem suffix_odd_bound {k : Nat} (w : Word k) (p d : Nat)
    (h : suffixBound w p d) : 3*p*numerator w ≤ oddCount w*d*2^k := by
  induction w generalizing p d with
  | empty => simp [numerator,oddCount]
  | @snoc k w odd ih =>
    obtain ⟨_,hu⟩ := h
    have hr : oddCount w*(2*d)*2^k = oddCount w*d*2^(k+1) := by
      rw [Nat.pow_succ]; ac_rfl
    cases odd with
    | false =>
      simp only [Bool.false_eq_true,if_false,Nat.one_mul] at hu
      simpa [numerator,oddCount,← hr] using ih p (2*d) hu
    | true =>
      simp only [if_true] at hu
      have last := Nat.mul_le_mul_right (2^k) (suffix_ratio hu)
      have hp := ih (3*p) (2*d) hu
      simp only [numerator,oddCount,if_true]
      rw [Nat.mul_add,Nat.succ_mul (oddCount w),Nat.add_mul,← hr]
      have he : 3*p*(3*numerator w) = 3*(3*p)*numerator w := by ac_rfl
      have hd : d*2^(k+1) = (2*d)*2^k := by rw [Nat.pow_succ]; ac_rfl
      rw [he,hd]
      exact Nat.add_le_add hp last

theorem intercept_at_record_odd_count {k : Nat} (w : Word k) (h : recordFrom w 1 1) :
    3*numerator w ≤ oddCount w*2^k := by
  simpa using suffix_odd_bound w 1 1 (record_suffix w 1 1 h)

end CollatzParityInterceptMean
