import Collatz.BinaryPrefix
import Collatz.Magnitude
import Collatz.Variation

/-!
# Two prefix estimates on any full binary interval

The squared discrepancy between the number of odd and even inputs
has mean at most t. The integer square root of the additive remainder
after scaling has mean at most 100. These constants are uniform in
the position of the interval.
-/
namespace Collatz

def windowSum (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => windowSum f s n + f (s+n)

theorem windowSum_add (f : Nat → Nat) (s m n : Nat) :
    windowSum f s (m+n) = windowSum f s m + windowSum f (s+m) n := by
  induction n with
  | zero => simp [windowSum]
  | succ n ih => rw [← Nat.add_assoc,windowSum,ih,windowSum,Nat.add_assoc,Nat.add_assoc s]

theorem windowSum_pairs {f g : Nat → Nat} {a b c L : Nat}
    (h : ∀ i, a*(g i + g (i+L)) ≤ b*f i + c) (s : Nat) :
    a*windowSum g s (2*L) ≤ b*windowSum f s L + c*L := by
  have pair (n : Nat) : a*(windowSum g s n + windowSum g (s+L) n) ≤
      b*windowSum f s n + c*n := by
    induction n with
    | zero => simp [windowSum]
    | succ n ih =>
      have hi := h (s+n)
      rw [Nat.mul_add] at hi ih
      rw [windowSum,windowSum,windowSum,Nat.add_right_comm s L n,Nat.mul_add,
        Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_succ]
      omega
  rw [Nat.two_mul,windowSum_add]
  exact pair L

theorem windowSum_markov {P : Nat → Prop} {f : Nat → Nat} {a : Nat}
    (h : ∀ i, P i → a ≤ f i) (s n : Nat) :
    a*tally P s n ≤ windowSum f s n := by
  induction n with
  | zero => simp [windowSum,tally]
  | succ n ih =>
    rw [windowSum,tally_add P s n 1,tally_one,Nat.mul_add]
    split
    · rename_i he
      rw [Nat.mul_one]
      exact Nat.add_le_add ih (h _ he)
    · simp only [Nat.mul_zero,Nat.add_zero]
      omega

def imbalance (t n : Nat) : Nat := (2*(digitCount t n : Int)-t).natAbs

def remainderRoot (t n : Nat) : Nat := Nat.sqrt (digitShift t n / 2^t)

private theorem abs_square (x : Int) :
    ((x+1).natAbs)^2 + ((x-1).natAbs)^2 = 2*x.natAbs^2 + 2 := by
  rcases Int.lt_trichotomy x 0 with h|h|h
  · have hl : (x+1).natAbs+1=x.natAbs := by omega
    have hr : (x-1).natAbs=x.natAbs+1 := by omega
    rw [hr,← hl]
    grind
  · subst x; decide
  · have hl : (x+1).natAbs=x.natAbs+1 := by omega
    have hr : (x-1).natAbs+1=x.natAbs := by omega
    rw [hl,← hr]
    grind

theorem imbalance_square (t n : Nat) :
    imbalance (t+1) n ^ 2 + imbalance (t+1) (n+2^t) ^ 2 = 2 * imbalance t n ^ 2 + 2 := by
  have h := next_bit t n
  obtain ⟨_,he,_⟩ := digit_period t n
  unfold imbalance
  rw [digitCount,digitCount,he]
  let x := 2*(digitCount t n : Int)-t
  rcases Nat.mod_two_eq_zero_or_one (digitEnd t n) with hb | hb
  · rw [show 2*((digitCount t n+digitEnd t n%2 : Nat):Int)-(↑(t+1:Nat):Int)=x-1 by
          unfold x; omega,
        show 2*((digitCount t n+digitEnd t (n+2^t)%2 : Nat):Int)-(↑(t+1:Nat):Int)=x+1 by
          unfold x; omega,Nat.add_comm]
    exact abs_square x
  · rw [show 2*((digitCount t n+digitEnd t n%2 : Nat):Int)-(↑(t+1:Nat):Int)=x+1 by
          unfold x; omega,
        show 2*((digitCount t n+digitEnd t (n+2^t)%2 : Nat):Int)-(↑(t+1:Nat):Int)=x-1 by
          unfold x; omega]
    exact abs_square x

theorem imbalance_bound (t a : Nat) :
    windowSum (fun i => imbalance t i ^ 2) a (2^t) ≤ t*2^t := by
  induction t with
  | zero => simp [windowSum,imbalance,digitCount]
  | succ t ih =>
    have g := windowSum_pairs (a := 1) (b := 2) (c := 2) (L := 2^t)
      (f := fun i => imbalance t i ^ 2) (g := fun i => imbalance (t+1) i ^ 2)
      (fun i => by rw [Nat.one_mul]; exact Nat.le_of_eq (imbalance_square _ _)) a
    rw [Nat.pow_succ',Nat.succ_mul t,Nat.mul_left_comm t 2]
    omega

private theorem root_pair {e L : Nat} (hL : 0<L) :
    100*(Nat.sqrt (e/(2*L)) + Nat.sqrt ((3*e+L)/(2*L))) ≤ 194*Nat.sqrt (e/L)+600 := by
  let x := Nat.sqrt (e/L)
  let y := Nat.sqrt (e/(2*L))
  let z := Nat.sqrt ((3*e+L)/(2*L))
  have h₀ : e<(x+1)*(x+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_sqrt _)
  have h₁ : y*y*(2*L)≤e := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sqrt_le _)
  have h₂ : z*z*(2*L)≤3*e+L := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sqrt_le _)
  have hl : 2*(y*y) ≤ (x+1)*(x+1)+2 := by
    apply Nat.le_of_mul_le_mul_right _ hL
    rw [Nat.mul_comm 2, Nat.mul_assoc,Nat.add_mul]
    omega
  have hr : 2*(z*z) ≤ 3*((x+1)*(x+1))+2 := by
    apply Nat.le_of_mul_le_mul_right _ hL
    rw [Nat.mul_comm 2, Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 3]
    omega
  change 100*(y+z) ≤ 194*x+600
  have := small_root hl
  have := large_root hr
  omega

theorem remainder_pair (t n : Nat) :
    100*(remainderRoot (t+1) n + remainderRoot (t+1) (n+2^t)) ≤
      194*remainderRoot t n + 600 := by
  have h := next_bit t n
  obtain ⟨_,_,he⟩ := digit_period t n
  unfold remainderRoot
  rw [digitShift,digitShift,he,Nat.pow_succ' (n := t)]
  rcases Nat.mod_two_eq_zero_or_one (digitEnd t n) with hb|hb
  · rw [ite_eq_left hb,ite_eq_right (by omega : digitEnd t (n+2^t)%2≠0)]
    exact root_pair (Nat.two_pow_pos t)
  · rw [ite_eq_right (by omega : digitEnd t n%2≠0),ite_eq_left (by omega : digitEnd t (n+2^t)%2=0),
      Nat.add_comm (Nat.sqrt _)]
    exact root_pair (Nat.two_pow_pos t)

theorem remainder_bound (t a : Nat) :
    windowSum (remainderRoot t) a (2^t) ≤ 100*2^t := by
  induction t with
  | zero => simp [windowSum,remainderRoot,digitShift]; decide +kernel
  | succ t ih =>
    have := windowSum_pairs (remainder_pair t) a
    rw [Nat.pow_succ']
    omega

end Collatz
