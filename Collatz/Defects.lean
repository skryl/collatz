import Collatz.Word

/-!
Exact cut identities for the sparse error estimate in notes/Defects.md.
A change of reference is allowed at any time. The accumulated errors on
each nonempty prefix are nonzero if the integer differences never vanish.
-/
namespace Collatz

def defect (n : Nat) (y : Nat → Int) (j : Nat) : Int :=
  2*y (j+1) - (3:Int)^(orbit n j % 2)*y j

def charges (n : Nat) (y : Nat → Int) (N : Nat) : Nat → Int
  | 0 => (3:Int)^(odds n N)*y 0
  | j+1 => charges n y N j +
      (2:Int)^j*((3:Int)^(odds n N - odds n (j+1))*defect n y j)

theorem charges_eq {j N : Nat} (n : Nat) (y : Nat → Int) (h : j ≤ N) :
    charges n y N j = (2:Int)^j*((3:Int)^(odds n N - odds n j)*y j) := by
  induction j with
  | zero => simp [charges, odds]
  | succ j ih =>
    have le : odds n (j+1) ≤ odds n N := by
      obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le h
      rw [e, odds_add n (j+1) u]
      omega
    rw [charges, ih (by omega), defect, Int.pow_succ]
    have e : odds n N - odds n j =
        odds n N - odds n (j+1) + orbit n j % 2 := by rw [odds] at le ⊢; omega
    rw [e, Int.pow_add, Int.mul_sub, Int.mul_sub, Int.mul_assoc ((3:Int)^_)]
    have a : (2:Int)^j * ((3:Int)^(odds n N-odds n (j+1))*(2*y (j+1))) =
        (2:Int)^j*2*((3:Int)^(odds n N-odds n (j+1))*y (j+1)) := by ac_rfl
    omega

theorem charges_end (n N : Nat) (y : Nat → Int) :
    charges n y N N = (2:Int)^N*y N := by
  simp [charges_eq n y (Nat.le_refl N)]

theorem charges_nonzero {j N : Nat} {y : Nat → Int} (n : Nat)
    (h : j ≤ N) (hy : y j ≠ 0) : charges n y N j ≠ 0 := by
  rw [charges_eq n y h]
  exact Int.mul_ne_zero (Int.pow_ne_zero (by decide))
    (Int.mul_ne_zero (Int.pow_ne_zero (by decide)) hy)

def rounded (n j : Nat) : Int := ((orbit n j + 1) / 2 : Nat)

theorem rounded_positive {n : Nat} (h : 0 < n) (j : Nat) : 0 < rounded n j := by
  unfold rounded
  have := orbit_pos h j
  omega

theorem rounded_defect (n j : Nat) :
    defect n (rounded n) j = (orbit n (j+1)%2 : Nat) - ((orbit n j%2 : Nat) : Int) := by
  unfold defect rounded
  change 2*(((step (orbit n j)+1)/2 : Nat) : Int) - _ =
    (step (orbit n j)%2 : Nat) - ((orbit n j%2 : Nat) : Int)
  rcases Nat.mod_two_eq_zero_or_one (orbit n j) with e|e <;>
    simp [e, step] <;> omega

/-- A rational reference, with odd denominator D, follows a given bit.
If it meets an integer, that bit and the next height are forced. -/
theorem reference_step {x b : Nat} {D z : Int} (hd : D % 2 = 1)
    (hb : b = 0 ∨ b = 1)
    (hs : 2*z = (3:Int)^b*(D*x)+D*b) :
    x%2 = b ∧ z = D*(step x : Int) := by
  have hp : (D*x)%2 = ((x%2 : Nat) : Int) := by
    rw [Int.mul_emod, hd, Int.one_mul, Int.emod_emod]
    omega
  rcases hb with rfl|rfl
  · simp at hs
    have hx : x%2 = 0 := by omega
    have e : 2*(step x : Int) = x := by simp [step,hx]; omega
    have g := congrArg (fun u => D*u) e
    rw [Int.mul_left_comm D 2] at g
    exact ⟨hx, by omega⟩
  · simp at hs
    have hx : x%2 = 1 := by omega
    have e : 2*(step x : Int) = 3*(x:Int)+1 := by simp [step,hx]; omega
    have g := congrArg (fun u => D*u) e
    rw [Int.mul_add, Int.mul_one, Int.mul_left_comm D 2, Int.mul_left_comm D 3] at g
    exact ⟨hx, by omega⟩

theorem reference_return {x p : Nat} {b : Nat → Nat} {z : Nat → Int} {D : Int}
    (hd : D % 2 = 1) (h0 : z 0 = D*x) (hp : z p = z 0)
    (bits : ∀ j < p, b j = 0 ∨ b j = 1)
    (hs : ∀ j < p, 2*z (j+1) = (3:Int)^(b j)*z j+D*b j) :
    orbit x p = x := by
  have go (j : Nat) (hj : j ≤ p) : z j = D*orbit x j := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      have e := hs j hj
      rw [ih (by omega)] at e
      exact (reference_step hd (bits j hj) e).2
  have a := go p (Nat.le_refl p)
  rw [hp, h0] at a
  have h := Int.eq_of_mul_eq_mul_left (by omega : D ≠ 0) a
  omega


/-- Changing the reference at the right endpoint of a step produces
twice the difference of the two reference numerators. -/
theorem reference_defect (n j : Nat) (D a : Int) (z : Nat → Int)
    (h : 2*a = (3:Int)^(orbit n j % 2)*z j + D*(orbit n j % 2 : Nat)) :
    defect n (fun i => D*orbit n i - z i) j = 2*(a-z (j+1)) := by
  have e : 2*(orbit n (j+1) : Int) =
      (3:Int)^(orbit n j % 2)*orbit n j + (orbit n j % 2 : Nat) := by
    change 2*(step (orbit n j) : Int) = _
    rcases Nat.mod_two_eq_zero_or_one (orbit n j) with p|p <;>
      simp [step, p] <;> omega
  have v := congrArg (fun i => D*i) e
  rw [Int.mul_add, Int.mul_left_comm D 2, Int.mul_left_comm D ((3:Int)^_)] at v
  unfold defect
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  omega

/-- The area between cumulative counts equals the difference of
weighted totals when the counts finish at the same value. -/
theorem cut_area (t f : Nat → Nat) {k : Nat}
    (h : ∀ i < k, t i ≤ t (i+1)) :
    t k * total f (k+1) =
    total (fun i => t i * f i) (k+1) +
      total (fun i => (t (i+1)-t i)*total f (i+1)) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have a := ih (fun i hi => h i (by omega))
    have v : t (k+1) * total f (k+1) =
        (t (k+1)-t k) * total f (k+1) + t k * total f (k+1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (h k (by omega))]
    rw [total, Nat.mul_add, v, a]
    conv => rhs; lhs; rw [total]
    conv => rhs; rhs; rw [total]
    omega

theorem basis_times {k : Nat} (t f g : Nat → Nat)
    (start : t 0 = 0) (h : ∀ i < k, t i ≤ t (i+1))
    (cuts : ∀ i < k, total g (i+1)+1 ≤ total f (i+1))
    (size : total f (k+1) = total g (k+1)) :
    total (fun i => t i * f i) (k+1) + t k ≤ total (fun i => t i * g i) (k+1) := by
  have a := cut_area t f h
  have b := cut_area t g h
  have v : total (fun i => t (i+1)-t i) k = t k := by
    clear a b size cuts
    induction k with
    | zero => simp [total,start]
    | succ k ih =>
      rw [total, ih (fun i hi => h i (by omega))]
      have := h k (by omega)
      omega
  have l : total (fun i => (t (i+1)-t i)*total g (i+1) + (t (i+1)-t i)) k ≤
      total (fun i => (t (i+1)-t i)*total f (i+1)) k := by
    apply total_le
    intro i hi
    exact Nat.mul_le_mul_left _ (cuts i hi)
  rw [total_add, v] at l
  rw [size] at a
  omega

end Collatz
