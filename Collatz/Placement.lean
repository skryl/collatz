import Collatz.PowerGrid
import Collatz.Affine

/-!
# Placing an inverse image in a prescribed interval

First work modulo an odd q in the special class -1. On this class the
odd predecessor z = 2(x+1)/3 - 1 conjugates to a pure scaling after
adding one. Extra doublings restore the residue and control the size.
-/
namespace Collatz

/-- The half-open interval X < y ≤ (1 + 1/d) X, without division. -/
def Window (d X y : Nat) : Prop := X < y ∧ d*y ≤ (d+1)*X

/-- A run of t odd predecessors. Every two ordinary steps remove one
factor of two from z+1 and insert a factor of three. -/
private theorem retreat {x q t : Nat} (hx : 0 < x) (h : q*3^t ∣ x+1) :
    ∃ z, 0 < z ∧ q ∣ z+1 ∧ steps (2*t) z = x ∧ 3^t*(z+1) = 2^t*(x+1) := by
  induction t generalizing x with
  | zero => exact ⟨x,hx,by simpa using h,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨k,hk⟩ := h
    rw [Nat.pow_succ', Nat.mul_left_comm q, Nat.mul_assoc 3] at hk
    let a := q*3^t*k
    have ha : x+1 = 3*a := hk
    have hpos : 0 < a := by omega
    let y := 2*a-1
    have hy : y+1=2*a := by unfold y; omega
    have hdiv : q*3^t ∣ y+1 := ⟨2*k, by rw [hy]; unfold a; ac_rfl⟩
    obtain ⟨z,hz,hq,he,hs⟩ := ih (by omega : 0<y) hdiv
    refine ⟨z,hz,hq,?_,?_⟩
    · rw [Nat.mul_succ, steps_add, he, show y=2*(a-1)+1 by omega, steps_odd]
      omega
    · rw [Nat.pow_succ' (m := 3), Nat.mul_assoc, hs, hy, ha, Nat.pow_succ' (m := 2)]
      ac_rfl

private theorem preserve {q p x n : Nat} (hp : 2^p%q = 1%q)
    (hx : q ∣ x+1) (hn : p ∣ n) : q ∣ 2^n*x+1 := by
  obtain ⟨k,rfl⟩ := hn
  have he : 2^(p*k)%q = 1%q := by
    rw [Nat.pow_mul, Nat.pow_mod, hp, ← Nat.pow_mod, Nat.one_pow]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, he,
      ← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hx

private def cost (n A D i : Nat) := n+(A-D)*i+2*(D*i)

private structure Point (q x n A D i y : Nat) : Prop where
  pos : 0 < y
  res : q ∣ y+1
  hit : steps (cost n A D i) y = x
  size : (3^D)^i * (y + 2^(n+(A-D)*i)) = (2^A)^i * (2^n*(x+1))
  lo : 2^(n+(A-D)*i) ≤ y

private theorem point_exists {q p x n A D T : Nat} (hx : 0 < x)
    (hp : 2^p%q = 1%q) (hn : p ∣ n) (hd : p ∣ A-D) (hle : D ≤ A)
    (h : q*3^(D*T) ∣ x+1) (i : Nat) (hi : i ≤ T) :
    ∃ y, Point q x n A D i y := by
  have hv : q*3^(D*i) ∣ x+1 := Nat.dvd_trans
    (Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow _ (Nat.mul_le_mul_left D hi))) h
  obtain ⟨z,hz,hr,hh,hs⟩ := retreat hx hv
  let e := n+(A-D)*i
  refine ⟨2^e*z, Nat.mul_pos (Nat.two_pow_pos _) hz,
    preserve hp hr (Nat.dvd_add hn (Nat.dvd_mul_right_of_dvd hd i)),
    ?_, ?_, Nat.le_mul_of_pos_right _ hz⟩
  · unfold cost
    rw [steps_add, steps_halve, hh]
  · change (3^D)^i * (2^e*z+2^e) = _
    rw [← Nat.mul_succ, ← Nat.pow_mul, Nat.mul_left_comm, hs, ← Nat.mul_assoc, ← Nat.pow_add]
    have he : e+D*i=A*i+n := by
      unfold e
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hle, Nat.add_comm]
    rw [he, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]

private theorem point_next {q x n A D i y z : Nat}
    (hy : Point q x n A D i y) (hz : Point q x n A D (i+1) z) (hle : D ≤ A) :
    3^D*z ≤ 2^A*y := by
  have he := hz.size
  rw [Nat.pow_succ, Nat.pow_succ' (m := 2^A), Nat.mul_assoc (2^A), ← hy.size, Nat.mul_left_comm (2^A),
      Nat.mul_assoc] at he
  have hc := Nat.mul_left_cancel (Nat.pow_pos (Nat.pow_pos (by decide : 0<3))) he
  rw [Nat.mul_add, Nat.mul_add (2^A)] at hc
  have h : 2^A*2^(n+(A-D)*i) ≤ 3^D*2^(n+(A-D)*(i+1)) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) D))
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_succ (A-D)]
    exact Nat.le_of_eq (congrArg (2^·) (by omega))
  omega

/-- With enough ternary precision at the seed, cross a full multiplicative
period. Only the first crossing of X matters. -/
private theorem place_seed {q p x n A D d T X : Nat} (hx : 0 < x)
    (hp : 2^p%q = 1%q) (hn : p ∣ n) (hd : p ∣ A-D) (hle : D ≤ A)
    (h : q*3^(D*T) ∣ x+1) (hgrid : d*2^A ≤ (d+1)*3^D)
    (hT : 2*2^p * (3^D)^T < (2^A)^T)
    (h₁ : 2^n*x ≤ X) (h₂ : X < 2^p*(2^n*x)) :
    ∃ y j, Window d X y ∧ q ∣ y+1 ∧ j ≤ cost n A D T ∧ steps j y = x := by
  have H := point_exists hx hp hn hd hle h
  let P (i : Nat) := ∃ y, Point q x n A D i y ∧ X < y
  have h₀ : ¬P 0 := by
    rintro ⟨y,hy,hy'⟩
    have he := hy.size
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_succ] at he
    omega
  have hlast : P T := by
    obtain ⟨y,hy⟩ := H T (Nat.le_refl _)
    refine ⟨y,hy,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := 2*(3^D)^T)
    calc
      _ < 2*(3^D)^T*(2^p*(2^n*x)) :=
        Nat.mul_lt_mul_of_pos_left h₂ (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide))))
      _ = 2*2^p*(3^D)^T*(2^n*x) := by ac_rfl
      _ ≤ (2^A)^T*(2^n*(x+1)) := Nat.mul_le_mul (Nat.le_of_lt hT) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := hy.size.symm
      _ ≤ (3^D)^T*(y+y) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hy.lo _)
      _ = _ := by rw [← Nat.two_mul]; ac_rfl
  obtain ⟨i,hi,hprev,y,hy,hy'⟩ := crossing h₀ hlast
  obtain ⟨w,hw⟩ := H i (Nat.le_of_lt hi)
  have hw' : w ≤ X := Nat.le_of_not_gt (fun hl => hprev ⟨w,hw,hl⟩)
  refine ⟨y,_,⟨hy',?_⟩,hy.res,?_,hy.hit⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 3) (n := D))
    calc
      _ = d*(3^D*y) := by ac_rfl
      _ ≤ d*(2^A*w) := Nat.mul_le_mul_left _ (point_next hw hy hle)
      _ = d*2^A*w := by ac_rfl
      _ ≤ (d+1)*3^D*X := Nat.mul_le_mul hgrid hw'
      _ = _ := by ac_rfl
  · exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (A-D) hi) _)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hi))

/-- An ordinary path with bounded multiplicative overhead over the
unavoidable constraint y ≤ 2^t*x. The first argument C is the overhead. -/
def Fast (C y x : Nat) : Prop := ∃ t, steps t y = x ∧ 2^t*x ≤ C*y

theorem Fast.trans {C D x y z : Nat} (h : Fast C x y) (g : Fast D y z) : Fast (C*D) x z := by
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj'⟩ := g
  refine ⟨i+j,by rw [steps_add,hi,hj],?_⟩
  calc
    _ = 2^i*(2^j*z) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ 2^i*(D*y) := Nat.mul_le_mul_left _ hj'
    _ = D*(2^i*y) := by ac_rfl
    _ ≤ D*(C*x) := Nat.mul_le_mul_left _ hi'
    _ = _ := by ac_rfl

theorem steps_upper (t y : Nat) : steps t y ≤ 4^t*y := by
  induction t with
  | zero => simp [steps]
  | succ i ih =>
    rw [steps, Nat.pow_succ', Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
    unfold step
    split <;> omega

theorem fast_of_bound {y x j b : Nat} (hj : j ≤ b) (he : steps j y = x) :
    Fast (8^b) y x := by
  refine ⟨j,he,?_⟩
  subst x
  calc
    _ ≤ 2^j*(4^j*y) := Nat.mul_le_mul_left _ (steps_upper j y)
    _ = 8^j*y := by rw [← Nat.mul_assoc, ← Nat.mul_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)

private theorem scale_window {p x X : Nat} (hp : 0 < p) (hx : 0 < x) (hle : x ≤ X) :
    ∃ n, p ∣ n ∧ 2^n*x ≤ X ∧ X < 2^p*(2^n*x) := by
  have h₀ : ¬(X < 2^(p*0)*x) := by simp; omega
  have hX : X < 2^(p*X)*x :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left X hp))
        (Nat.le_mul_of_pos_right _ hx))
  obtain ⟨i,_,h₁,h₂⟩ := crossing (P := fun i => X < 2^(p*i)*x) h₀ hX
  refine ⟨p*i,Nat.dvd_mul_right _ _,Nat.le_of_not_gt h₁,?_⟩
  rwa [Nat.mul_succ, Nat.add_comm (p*i), Nat.pow_add, Nat.mul_assoc] at h₂

/-- Uniform fast inverse placement in the class -1 modulo an odd q.
Both constants are independent of the target z and the interval scale X. -/
theorem place_minus_one {q d : Nat} (hq : q%2=1) (hd : 0 < d) :
    ∃ K C : Nat, 0 < K ∧ 0 < C ∧ ∀ z X : Nat, z%3 ≠ 0 → K*z ≤ X →
      ∃ y, Window d X y ∧ q ∣ y+1 ∧ Fast C y z := by
  obtain ⟨p,hp,hper⟩ := two_period hq
  obtain ⟨A,D,hdiv,hle,hlt,hgrid⟩ := upper_grid hd hp
  let T := 2*2^p*3^D
  let L := q*3^(D*T)
  have hl : 0 < L := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  obtain ⟨B,hB⟩ := uniform_progression L (L-1) 0 hl
  refine ⟨2^B,2^(cost 0 A D T)*8^B,Nat.two_pow_pos _,
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)),?_⟩
  intro z X hz hX
  obtain ⟨k,hk,j,hj,he⟩ := hB z hz
  let x := L-1+L*k
  have hx : 0 < x := by unfold x; have := Nat.mul_pos hl hk; omega
  have hv : L ∣ x+1 := ⟨k+1,by unfold x; rw [Nat.mul_succ]; omega⟩
  have hsmall : x ≤ X := by
    have hh := steps_bound j x
    rw [show steps j x = z from he] at hh
    exact Nat.le_trans hh (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)) hX)
  obtain ⟨n,hn,h₁,h₂⟩ := scale_window hp hx hsmall
  obtain ⟨y,i,hy,hr,hi,hyx⟩ := place_seed hx hper hn hdiv hle hv hgrid
    (ratio_power (Nat.pow_pos (by decide)) hlt (2*2^p)) h₁ h₂
  refine ⟨y,hy,hr,Fast.trans (y := x) ?_ (fast_of_bound hj he)⟩
  refine ⟨i,hyx,?_⟩
  calc
    _ ≤ 2^(cost n A D T)*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
    _ = 2^(cost 0 A D T)*(2^n*x) := by
      rw [show cost n A D T = cost 0 A D T+n by unfold cost; omega, Nat.pow_add, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans h₁ (Nat.le_of_lt hy.1))

end Collatz
