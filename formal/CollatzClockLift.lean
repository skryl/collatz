import Std

/-! Exact ordinary and shortcut clock shifts for an inverse Collatz family.
The parameter v is any natural number, including zero in the iterate identities. -/
namespace CollatzClockLift

def ordinary (n : Nat) : Nat := if n%2=0 then n/2 else 3*n+1

def shortcut (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | t+1, n => iter f t (f n)

private theorem iter_add (f : Nat → Nat) (a b n : Nat) :
    iter f (a+b) n = iter f b (iter f a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add,iter,iter,ih]

private theorem even_C (m : Nat) : ordinary (2*m) = m := by simp [ordinary]
private theorem even_T (m : Nat) : shortcut (2*m) = m := by simp [shortcut]

private theorem odd_C (m : Nat) : ordinary (1+4*m) = 2*(2*(1+3*m)) := by
  unfold ordinary
  split <;> omega

private theorem odd_T (m : Nat) : shortcut (1+4*m) = 2*(1+3*m) := by
  unfold shortcut
  split <;> omega

private theorem one_block_C (m : Nat) : iter ordinary 3 (1+4*m) = 1+3*m := by
  simp [iter,odd_C,even_C]

private theorem one_block_T (m : Nat) : iter shortcut 2 (1+4*m) = 1+3*m := by
  simp [iter,odd_T,even_T]

private theorem lift_iter (f : Nat → Nat) (h : Nat)
    (block : ∀ m, iter f h (1+4*m) = 1+3*m) (j v : Nat) :
    iter f (h*j) (1+4^j*v) = 1+3^j*v := by
  induction j generalizing v with
  | zero => simp [iter]
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm (h*j), iter_add, Nat.pow_succ 4 j]
    have h4 : 4^j*4*v = 4*(4^j*v) := by ac_rfl
    have h3 : 3*(4^j*v) = 4^j*(3*v) := by ac_rfl
    rw [h4,block,h3,ih,Nat.pow_succ, Nat.mul_assoc]

theorem ordinary_lift (j v : Nat) : iter ordinary (3*j) (1+4^j*v) = 1+3^j*v :=
  lift_iter ordinary 3 one_block_C j v

theorem shortcut_lift (j v : Nat) : iter shortcut (2*j) (1+4^j*v) = 1+3^j*v :=
  lift_iter shortcut 2 one_block_T j v

private theorem dyadic (f : Nat → Nat) (even : ∀ m, f (2*m) = m) (d n : Nat) :
    iter f d (2^d*n) = n := by
  induction d with
  | zero => simp [iter]
  | succ d ih =>
    have he : 2^(d+1)*n = 2*(2^d*n) := by rw [Nat.pow_succ]; ac_rfl
    rw [he,iter,even,ih]

theorem dyadic_ordinary_lift (d j v : Nat) :
    iter ordinary (d+3*j) (2^d*(1+4^j*v)) = 1+3^j*v := by
  rw [iter_add,dyadic ordinary even_C,ordinary_lift]

theorem dyadic_shortcut_lift (d j v : Nat) :
    iter shortcut (d+2*j) (2^d*(1+4^j*v)) = 1+3^j*v := by
  rw [iter_add,dyadic shortcut even_T,shortcut_lift]

/-- All earlier values of a single inverse block lie strictly above its endpoint
when the inverse parameter is positive. -/
private theorem block_C_above {m t : Nat} (hm : 0<m) (ht : t<3) :
    1+3*m < iter ordinary t (1+4*m) := by
  have h : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [iter,odd_C,even_C] <;> omega

private theorem block_T_above {m t : Nat} (hm : 0<m) (ht : t<2) :
    1+3*m < iter shortcut t (1+4*m) := by
  have h : t=0 ∨ t=1 := by omega
  rcases h with rfl | rfl <;> simp [iter,odd_T] <;> omega

private theorem above_lift (f : Nat → Nat) (h : Nat)
    (block : ∀ m, iter f h (1+4*m) = 1+3*m)
    (above : ∀ {m t}, 0<m → t<h → 1+3*m < iter f t (1+4*m))
    {j v t : Nat} (hv : 0<v) (ht : t<h*j) :
    1+3^j*v < iter f t (1+4^j*v) := by
  induction j generalizing t v with
  | zero => simp at ht
  | succ j ih =>
    have h4 : 4^(j+1)*v = 4*(4^j*v) := by rw [Nat.pow_succ]; ac_rfl
    have h3 : 3*(4^j*v) = 4^j*(3*v) := by ac_rfl
    have endEq : 3^(j+1)*v = 3^j*(3*v) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [h4,endEq]
    by_cases early : t<h
    · have now := above (m := 4^j*v) (Nat.mul_pos (Nat.pow_pos (by decide : 0<4)) hv) early
      rw [h3] at now
      have order := Nat.mul_le_mul_right (3*v) (Nat.pow_le_pow_left (by decide : 3≤4) j)
      omega
    · have shift : t = h+(t-h) := by omega
      rw [shift,iter_add,block,h3]
      apply ih (by omega)
      rw [Nat.mul_succ] at ht
      omega

theorem before_ordinary_lift {j v t : Nat} (hv : 0<v) (ht : t<3*j) :
    1+3^j*v < iter ordinary t (1+4^j*v) :=
  above_lift ordinary 3 one_block_C block_C_above hv ht

theorem before_shortcut_lift {j v t : Nat} (hv : 0<v) (ht : t<2*j) :
    1+3^j*v < iter shortcut t (1+4^j*v) :=
  above_lift shortcut 2 one_block_T block_T_above hv ht

private theorem before_dilated (f : Nat → Nat) (even : ∀ m, f (2*m) = m)
    {d h n a t : Nat} (hn : 0<n) (ha : a≤n)
    (earlier : ∀ j, j<h → a < iter f j n) (ht : t<d+h) :
    a < iter f t (2^d*n) := by
  by_cases hd : t<d
  · have he : d = t+(d-t) := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d-t by omega)
    have hbig := Nat.mul_lt_mul_of_pos_right (show 1<2^(d-t) by omega) hn
    simp only [Nat.one_mul] at hbig
    have hh : 2^d*n = 2^t*(2^(d-t)*n) := by
      conv => lhs; rw [he,Nat.pow_add,Nat.mul_assoc]
    rw [hh,dyadic f even]
    omega
  · rw [show t = d + (t-d) by omega, iter_add, dyadic f even]
    exact earlier _ (by omega)

theorem before_dyadic_ordinary {d j v t : Nat} (hv : 0<v) (ht : t<d+3*j) :
    1+3^j*v < iter ordinary t (2^d*(1+4^j*v)) := by
  apply before_dilated ordinary even_C (by omega) _ (fun _ => before_ordinary_lift hv) ht
  exact Nat.add_le_add_left (Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 3≤4) j)) _

theorem before_dyadic_shortcut {d j v t : Nat} (hv : 0<v) (ht : t<d+2*j) :
    1+3^j*v < iter shortcut t (2^d*(1+4^j*v)) := by
  apply before_dilated shortcut even_T (by omega) _ (fun _ => before_shortcut_lift hv) ht
  exact Nat.add_le_add_left (Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 3≤4) j)) _

end CollatzClockLift
