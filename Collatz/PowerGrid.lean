import Collatz.Permutation

/-!
# A one-sided multiplicative grid

The ratio of a power of two to a power of three can approach one from
above even when both exponents must be multiples of a prescribed period.
All bounds here use only natural numbers.
-/

namespace Collatz

/-- A change of truth value somewhere in a finite sequence. Monotonicity
is unnecessary. -/
theorem crossing {P : Nat → Prop} (h₀ : ¬ P 0) {N : Nat} (hN : P N) :
    ∃ i, i < N ∧ ¬ P i ∧ P (i+1) := by
  induction N with
  | zero => exact False.elim (h₀ hN)
  | succ n ih =>
    by_cases h : P n
    · obtain ⟨i,hi,h₁,h₂⟩ := ih h
      exact ⟨i,by omega,h₁,h₂⟩
    · exact ⟨n,by omega,h,hN⟩

/-- Integer form of Bernoulli's inequality. -/
theorem ratio_power {u v : Nat} (hu : 0 < u) (huv : u < v) (A : Nat) :
    A * u^(A*u) < v^(A*u) := by
  have lower (i : Nat) : (u+i)*u^i ≤ u*v^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ : (u+i+1)*u ≤ (u+i)*v := by
        calc
          _ ≤ (u+i)*(u+1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (u+i), Nat.mul_one]
            omega
          _ ≤ _ := Nat.mul_le_mul_left _ huv
      calc
        _ = (u+i+1)*u*u^i := by rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc u i]
        _ ≤ (u+i)*v*u^i := Nat.mul_le_mul_right _ h₁
        _ = (u+i)*u^i*v := by ac_rfl
        _ ≤ u*v^i*v := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]
  apply Nat.lt_of_mul_lt_mul_left (a := u)
  calc
    _ = A*u*u^(A*u) := by ac_rfl
    _ < (u+A*u)*u^(A*u) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu)
    _ ≤ _ := lower _

private theorem same_bucket {d x y a b : Nat}
    (hb : 0 < b) (hax : a ≤ x) (he : d*x/a = d*y/b) :
    d*(y*a) ≤ (d+1)*(x*b) := by
  have h₁ : d*y ≤ b*(d*x/a + 1) := by rw [he]; exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hb)
  calc
    _ = d*y*a := by ac_rfl
    _ ≤ b*(d*x/a+1)*a := Nat.mul_le_mul_right _ h₁
    _ = (d*x/a*a+a)*b := by grind
    _ ≤ (d*x+x)*b := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_mul_le_self _ _) hax)
    _ = _ := by grind

private theorem close_either {d p : Nat} (hd : 0 < d) (hp : 0 < p) :
    ∃ A D : Nat, p ∣ A ∧ p ∣ D ∧ 0 < D ∧
      d*2^A ≤ (d+1)*3^D ∧ d*3^D ≤ (d+1)*2^A := by
  let X (i : Nat) := 3^(p*i)
  let R (i : Nat) := (X i).log2
  let bin (i : Nat) := d*X i / 2^(R i)
  have hx (i : Nat) : 0 < X i := Nat.pow_pos (by decide)
  have lo (i : Nat) : 2^(R i) ≤ X i := Nat.log2_self_le (Nat.ne_of_gt (hx i))
  have hbin (i : Nat) : bin i < 2*d := by
    have h : X i < 2^(R i+1) :=
      (Nat.log2_lt (Nat.ne_of_gt (hx i))).mp (Nat.lt_succ_self _)
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [Nat.pow_succ'] at h
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h hd) (by ac_rfl)
  let code (i : Nat) := bin i*p+R i%p
  have hcode (i : Nat) : code i < 2*d*p := by
    have h := Nat.mul_le_mul_right p (show bin i+1 ≤ 2*d from hbin i)
    rw [Nat.succ_mul] at h
    have := Nat.mod_lt (R i) hp
    unfold code
    omega
  obtain ⟨i,j,hij,he⟩ := finite_repeat _ code hcode
  have hr : R i % p = R j % p := by
    simpa only [code, Nat.mul_add_mod, Nat.mul_comm _ p, Nat.mod_mod] using congrArg (· % p) he
  have hb : bin i = bin j := by
    unfold code at he
    rw [hr] at he
    exact Nat.mul_right_cancel hp (Nat.add_right_cancel he)
  have hle : R i ≤ R j := (Nat.le_log2 (Nat.ne_of_gt (hx j))).mpr
    (Nat.le_trans (lo i) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left p (by omega))))
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hij)
  have ha : p ∣ A := by
    have h := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hr.symm)
    rwa [hA,Nat.add_sub_cancel_left] at h
  have hj : X j = X i * 3^(p*b) := by unfold X; rw [hb',Nat.mul_add,Nat.pow_add]
  have hg := same_bucket (Nat.two_pow_pos _) (lo i) hb
  have hf := same_bucket (Nat.two_pow_pos _) (lo j) hb.symm
  rw [hj,hA,Nat.pow_add] at hg hf
  have hpos := Nat.mul_pos (hx i) (Nat.two_pow_pos (R i))
  refine ⟨A,p*b,ha,Nat.dvd_mul_right _ _,Nat.mul_pos hp (by omega),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hpos
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hf (Nat.le_of_eq (by ac_rfl)))
  · apply Nat.le_of_mul_le_mul_left _ hpos
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hg (Nat.le_of_eq (by ac_rfl)))

/-- A ratio 2^A / 3^D strictly above one, within 1/d of one.
The extra doublings A-D preserve residues of period p. -/
theorem upper_grid_periodic {d p : Nat} (hd : 0 < d) (hp : 0 < p) :
    ∃ A D : Nat, p ∣ A ∧ p ∣ D ∧ 3^D < 2^A ∧ d*2^A ≤ (d+1)*3^D := by
  obtain ⟨A,D,ha,hb,hD,hg,hf⟩ := close_either hd hp
  by_cases h : 3^D < 2^A
  · exact ⟨A,D,ha,hb,h,hg⟩
  have hne : 2^A ≠ 3^D := by
    cases A with
    | zero => exact Nat.ne_of_lt (Nat.one_lt_pow (by omega) (by decide))
    | succ n =>
      have h3 : 3^D%2=1 := by rw [Nat.pow_mod, show 3%2=1 by decide, Nat.one_pow]
      rw [Nat.pow_succ']
      omega
  have hlt : 2^A < 3^D := by omega
  let P (i : Nat) := 2^p*(2^A)^i ≤ (3^D)^i
  have h₀ : ¬P 0 := by
    have := Nat.one_lt_pow (Nat.ne_of_gt hp) (by decide : 1 < 2)
    simpa [P] using this
  obtain ⟨i,_,hprev,hnext⟩ :=
    crossing h₀ (N := 2^p*2^A) (Nat.le_of_lt (ratio_power (Nat.two_pow_pos A) hlt (2^p)))
  unfold P at hprev hnext
  rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc] at hnext
  refine ⟨p+A*i,D*i,Nat.dvd_add (Nat.dvd_refl p) (Nat.dvd_mul_right_of_dvd ha i),
    Nat.dvd_mul_right_of_dvd hb i,?_,?_⟩
  · rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    exact Nat.lt_of_not_ge hprev
  · rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos A)
    calc
      _ = d*(2^p*(2^A)^i*2^A) := by ac_rfl
      _ ≤ d*((3^D)^i*3^D) := Nat.mul_le_mul_left d hnext
      _ = d*3^D*(3^D)^i := by ac_rfl
      _ ≤ (d+1)*2^A*(3^D)^i := Nat.mul_le_mul_right _ hf
      _ = _ := by ac_rfl

theorem upper_grid {d p : Nat} (hd : 0 < d) (hp : 0 < p) :
    ∃ A D : Nat, p ∣ A-D ∧ D ≤ A ∧ 3^D < 2^A ∧ d*2^A ≤ (d+1)*3^D := by
  obtain ⟨A,D,ha,hb,h,hg⟩ := upper_grid_periodic hd hp
  have h' : 2^D < 2^A := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) D) h
  exact ⟨A,D,Nat.dvd_sub ha hb,Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp h'),h,hg⟩

end Collatz
