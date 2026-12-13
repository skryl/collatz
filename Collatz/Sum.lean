import Collatz.Survival

/-!
Finite contractions over natural indices. Keeping all entries nonnegative
makes injection bounds elementary, without subtraction or measure theory.
-/
namespace Collatz

theorem total_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_le {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_const (c n : Nat) : total (fun _ => c) n = c*n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.mul_succ]

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => c*f i) n = c*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.mul_add]

theorem total_split (f : Nat → Nat) (a b : Nat) :
    total f (a+b) = total f a + total (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [Nat.add_succ, total, ih, total, Nat.add_assoc]

theorem total_swap (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m =
      total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero => simp [total, total_const]
  | succ m ih =>
    rw [total, ih]
    exact (total_add (fun j => total (fun i => f i j) m) (f m) n).symm

theorem total_delta (f : Nat → Nat) (x b : Nat) :
    total (fun j => if x = j then f j else 0) b =
      if x < b then f x else 0 := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [total, ih]
    by_cases e : x = b
    · simp [e]
    · simp [e, show (x < b+1) ↔ (x < b) by omega]

def DistinctOn (x : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, ∀ j < N, x i = x j → i = j

theorem single_fiber {x : Nat → Nat} {N : Nat} (hx : DistinctOn x N) (a c : Nat) :
    total (fun i => if x i = a then c else 0) N ≤ c := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [total]
    by_cases h : x n = a
    · have z : total (fun i => if x i = a then c else 0) n = 0 := by
        rw [total_zero]
        intro i hi
        have e : x i ≠ a := by
          intro g
          have := hx i (by omega) n (by omega) (g.trans h.symm)
          omega
        simp [e]
      simp [z, h]
    · simp [h, ih (fun i hi j hj => hx i (by omega) j (by omega))]

/-- Close the output index of a partial permutation against any nonnegative test. -/
theorem injection_test {x : Nat → Nat} {N : Nat} (hx : DistinctOn x N)
    (f : Nat → Nat) (b : Nat) :
    total (fun i => if x i < b then f (x i) else 0) N ≤ total f b := by
  let a (i j : Nat) := if x i = j then f j else 0
  have e : total (fun i => if x i < b then f (x i) else 0) N =
      total (fun i => total (a i) b) N :=
    total_congr fun i _ => (total_delta f (x i) b).symm
  rw [e, total_swap]
  exact total_le fun j _ => single_fiber hx j (f j)

def hits (x : Nat → Nat) (N b : Nat) :=
  total (fun i => if x i < b then 1 else 0) N

theorem hits_le {x : Nat → Nat} {N : Nat} (hx : DistinctOn x N) (b : Nat) :
    hits x N b ≤ b := by
  simpa [hits, total_const] using injection_test hx (fun _ => 1) b

end Collatz
