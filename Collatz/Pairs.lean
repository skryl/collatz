import Collatz.Affine

/-!
# Synchronizing two affine families

Work on an odd stride first. If the slopes agree we shrink the absolute
gap by selecting low bits. If the slope ratio is 3^h we align the clocks
by forcing one odd rule on the smaller slope. At no point do we need to
decide whether a given numerical pair merges.
-/
namespace Collatz

private theorem even_base {m : Nat} (hm : m%2=1) (x : Nat) :
    ∃ s u, x + m*s = 2*u := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · exact ⟨0,x/2,by simp; omega⟩
  · exact ⟨1,(x+m)/2,by simp; omega⟩

private theorem lift_low {x m s c u d : Nat} (h : x+m*s=c*(2*u+d)) (k : Nat) :
    x + m*(s+c*2*k) = c*(2*(u+m*k)+d) := by
  rw [Nat.mul_add, ← Nat.add_assoc, h]
  grind

/-- When d is odd, put 3d+1 = 2^(i+1)(2v+1). Selecting an anchor
of exact order i+1 leaves gap v after i+3 ordinary steps on both sides. -/
private theorem odd_gap {d : Nat} (hd : d%2=1) :
    ∃ i v, v < d ∧ 3*d+1 = 2^(i+1)*(2*v+1) := by
  obtain ⟨i,v,h⟩ := factor_two (n := (3*d+1)/2) (by omega)
  have := Nat.le_mul_of_pos_left (2*v+1) (Nat.two_pow_pos i)
  exact ⟨i,v,by omega,by rw [Nat.pow_succ', Nat.mul_assoc, ← h]; omega⟩

private theorem equal_gap {m : Nat} (hm : m%2=1) (x d : Nat) :
    Fuse 0 0 x m (x+d) m := by
  induction d using Nat.strongRecOn generalizing x m with
  | ind d ih =>
    by_cases hz : d = 0
    · subst d
      exact ⟨0,1,0,0,by decide,rfl,fun _ => rfl⟩
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · obtain ⟨s,u,hu⟩ := even_base hm x
      apply (ih (d/2) (by omega) hm u).prepend (p := 2) (s := s) (i := 1) (j := 1)
        (by decide) rfl
      · intro k
        rw [show x+m*(s+2*k)=2*(u+m*k) by grind]
        exact step_double _
      · intro k
        have hd : d = 2*(d/2) := by omega
        rw [show x+d+m*(s+2*k)=2*(u+d/2+m*k) by grind]
        exact step_double _
    · obtain ⟨i,v,hv,hd⟩ := odd_gap ho
      obtain ⟨s,u,hu⟩ := choose_order hm x (i+1)
      apply (ih v hv (by omega : (3*m)%2=1) (3*u+2)).prepend
        (s := s) (p := 2^(i+1)*2) (i := i+1+2) (j := i+1+2)
        (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) rfl
      · intro k
        rw [lift_low hu, steps_add, steps_halve, steps_odd]
        grind
      · intro k
        let y := x+d+m*(s+2^(i+1)*2*k)
        have hy : y = 2^(i+1)*(2*(u+m*k)+1)+d := by
          unfold y
          rw [Nat.add_right_comm, lift_low hu]
        have hy1 : step y = 2^(i+1)*(2*(3*(u+m*k)+2+v)) := by
          have hodd : y%2=1 := by rw [hy, Nat.pow_succ', Nat.mul_assoc]; omega
          rw [step, ite_eq_right (by omega), hy]
          grind
        change steps (i+1+2) y = _
        rw [show i+1+2=1+(i+1)+1 by omega, steps, steps_add]
        change step (steps (i+1) (step y)) = _
        rw [hy1, steps_halve, step_double]
        grind

private theorem equal_slopes {m : Nat} (hm : m%2=1) (x y : Nat) :
    Fuse 0 0 x m y m := by
  rcases Nat.le_total x y with h | h
  · simpa [Nat.add_sub_of_le h] using equal_gap hm x (y-x)
  · simpa [Nat.add_sub_of_le h] using (equal_gap hm y (x-y)).symm

/-- If the intercepts are not in the slope ratio, there is a common
halving prefix after which the first form is odd and the second even. -/
private theorem split_slopes {A m x y : Nat} (hA : A%2=1) (hm : m%2=1) (h : A*x ≠ y) :
    ∃ s i u v : Nat, x+m*s = 2^i*(2*u+1) ∧ y+A*m*s = 2^i*(2*v+0) := by
  have hs : ∃ i w, y = A*x + 2^i*(2*w+1) ∨ A*x = y + 2^i*(2*w+1) := by
    rcases Nat.lt_or_gt_of_ne h with hl | hl
    · obtain ⟨i,w,hw⟩ := factor_two (n := y-A*x) (by omega)
      exact ⟨i,w,.inl (by omega)⟩
    · obtain ⟨i,w,hw⟩ := factor_two (n := A*x-y) (by omega)
      exact ⟨i,w,.inr (by omega)⟩
  obtain ⟨i,w,hw⟩ := hs
  obtain ⟨s,u,hu⟩ := choose_order hm x i
  have ho : (A*(2*u+1))%2=1 := by rw [Nat.mul_mod, hA, show (2*u+1)%2=1 by omega]
  rcases hw with he | he
  · let v := (A*(2*u+1)+(2*w+1))/2
    have hv : A*(2*u+1)+(2*w+1)=2*v := by unfold v; omega
    refine ⟨s,i,u,v,hu,?_⟩
    rw [Nat.add_zero, ← hv]
    grind
  · have hh : 2^i*(A*(2*u+1)) = y+A*m*s + 2^i*(2*w+1) := by grind
    have hle : 2*w+1 ≤ A*(2*u+1) :=
      Nat.le_of_mul_le_mul_left (by rw [hh]; omega) (Nat.two_pow_pos i)
    let v := (A*(2*u+1)-(2*w+1))/2
    have hv : A*(2*u+1)=2*v+(2*w+1) := by unfold v; omega
    refine ⟨s,i,u,v,hu,?_⟩
    rw [hv, Nat.mul_add] at hh
    rw [Nat.add_zero]
    omega

private theorem odd_slopes (h : Nat) {m : Nat} (hm : m%2=1) (x y : Nat) :
    Fuse 0 h x m y (3^h*m) := by
  induction h generalizing m x y with
  | zero => simpa using equal_slopes hm x y
  | succ h ih =>
    let A := 3^(h+1)
    have hA : A%2=1 := by unfold A; rw [Nat.pow_mod, show 3%2=1 by decide, Nat.one_pow]
    have reduce {m : Nat} (hm : m%2=1) (x y : Nat) (hne : A*x ≠ y) :
        Fuse 0 (h+1) x m y (A*m) := by
      obtain ⟨s,i,u,v,hu,hv⟩ := split_slopes hA hm hne
      apply (ih (by omega : (3*m)%2=1) (3*u+2) v).prepend
        (p := 2^i*2) (s := s) (i := i+2) (j := i+1)
        (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) (by omega)
      · intro k
        rw [lift_low hu, steps_add, steps_halve, steps_odd]
        grind
      · intro k
        rw [lift_low hv, steps, steps_halve, Nat.add_zero, step_double]
        unfold A
        rw [Nat.pow_succ, Nat.mul_assoc (3^h)]
    by_cases he : A*x = y
    · -- When the intercepts are proportional, first make both forms odd.
      obtain ⟨s,u,hu⟩ := choose_order hm x 0
      rw [Nat.pow_zero, Nat.one_mul] at hu
      let v := A*(2*u+1)/2
      have hv : A*(2*u+1) = 2*v+1 := by
        have : (A*(2*u+1))%2=1 := by rw [Nat.mul_mod, hA, show (2*u+1)%2=1 by omega]
        unfold v
        omega
      have hxy : y+A*m*s = 2*v+1 := by grind
      have hne : A*(3*u+2) ≠ 3*v+2 := by
        have ha : 1 < A := Nat.one_lt_pow (by omega) (by decide)
        intro hf
        rw [Nat.mul_add, Nat.mul_left_comm] at hv hf
        simp only [Nat.mul_one, Nat.mul_two] at hv hf
        omega
      apply (reduce (by omega : (3*m)%2=1) (3*u+2) (3*v+2) hne).prepend
        (p := 2) (s := s) (i := 2) (j := 2) (by decide) (by omega)
      · intro k
        rw [show x+m*(s+2*k)=2*(u+m*k)+1 by grind, steps_odd]
        grind
      · intro k
        change steps 2 (y+A*m*(s+2*k)) = _
        rw [show y+A*m*(s+2*k)=2*(v+A*m*k)+1 by grind, steps_odd]
        grind
    · exact reduce hm x y he

/-- Strip one factor two from a stride, tracking the new exponent of
three and the corresponding additional ordinary step. -/
private theorem unfold_even (m a x : Nat) :
    ∃ c u : Nat, ∀ k, steps (1+c) (x+3^a*(2*m)*k) = u+3^(a+c)*m*k := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · refine ⟨0,x/2,?_⟩
    intro k
    have hx : x=2*(x/2) := by omega
    rw [show x+3^a*(2*m)*k=2*(x/2+3^a*m*k) by grind]
    exact step_double _
  · refine ⟨1,3*(x/2)+2,?_⟩
    intro k
    have hx : x=2*(x/2)+1 := by omega
    rw [show x+3^a*(2*m)*k=2*(x/2+3^a*m*k)+1 by grind, steps_odd, Nat.pow_succ]
    grind

/-- On a subprogression, the forms x + 3^a m n and y + 3^b m n
reach a common vertex at fixed ordinary times i,j with a+i=b+j. -/
theorem fuse_pair (a b x y m : Nat) (hm : 0 < m) :
    Fuse a b x (3^a*m) y (3^b*m) := by
  induction m using Nat.strongRecOn generalizing a b x y with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · obtain ⟨p,rfl⟩ := Nat.dvd_of_mod_eq_zero he
      obtain ⟨c,u,hu⟩ := unfold_even p a x
      obtain ⟨d,v,hv⟩ := unfold_even p b y
      apply (ih p (by omega) (a+c) (b+d) u v (by omega)).prepend
        (p := 1) (s := 0) (i := 1+c) (j := 1+d) (by decide) (by omega)
      · simpa only [Nat.zero_add, Nat.one_mul] using hu
      · simpa only [Nat.zero_add, Nat.one_mul] using hv
    · have ordered (a h x y : Nat) :
          Fuse a (a+h) x (3^a*m) y (3^(a+h)*m) := by
        have hm' : 3^a*m%2=1 := by
          rw [Nat.mul_mod, ho, Nat.pow_mod, show 3%2=1 by decide, Nat.one_pow]
        have H := (odd_slopes h hm' x y).offset a
        rwa [Nat.add_comm a h, Nat.pow_add, Nat.mul_assoc, Nat.add_comm h a]
      rcases Nat.le_total a b with h | h
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
        exact ordered a t x y
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
        exact (ordered b t y x).symm

/-- Removing h forced binary digits from a slope 6^h * 3^a * m leaves
a power of three. Each ordinary step increases its exponent by one. -/
private theorem strip_six (h a m x : Nat) :
    ∃ i u, ∀ k, steps i (x+6^h*(3^a*m)*k) = u+3^(a+i)*m*k := by
  induction h generalizing a x with
  | zero => exact ⟨0,x,by simp [steps]⟩
  | succ h ih =>
    obtain ⟨c,u,hu⟩ := unfold_even (6^h*m) (a+1) x
    obtain ⟨i,v,hv⟩ := ih (a+1+c) u
    refine ⟨1+c+i,v,?_⟩
    intro k
    rw [steps_add, show 6^(h+1)*(3^a*m)=3^(a+1)*(2*(6^h*m)) by
      rw [Nat.pow_succ, Nat.pow_succ]; grind, hu]
    rw [show 3^(a+1+c)*(6^h*m)=6^h*(3^(a+1+c)*m) by ac_rfl, hv]
    rw [show a+(1+c+i)=a+1+c+i by omega]

theorem fuse_six (h x y m : Nat) (hm : 0 < m) : Fuse 0 0 x (6^h*m) y m := by
  obtain ⟨i,u,hu⟩ := strip_six h 0 m x
  have H := fuse_pair i 0 u y m hm
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at H hu
  apply H.prepend (s := 0) (p := 1) (i := i) (j := 0) (by decide) (by omega)
  · simpa only [Nat.zero_add, Nat.one_mul] using hu
  · simp [steps]

end Collatz
