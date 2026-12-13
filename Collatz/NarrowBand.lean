import Collatz.TimeRows

/-!
# Width proportional to the square root of the tail exponent

For 0<a≤v and t≤32v², at most 2^(-a²) of the inputs have
|2q-t| ≥ 128av. Use the tilted weights at w=ceil(v/a).
The additional 256a² digits used to select the translation time
fit inside a band of size O(av) about the nominal count.
-/
namespace Collatz

private theorem weight_cost_aux {w t b : Nat} (hw : 0<w) (h : t≤b*(w*w)) :
    ((w+1)^2+w^2)^t ≤ 2^b*(2*((w+1)*w))^t := by
  let x := 2*((w+1)*w)
  have hx : 0<x := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hw)
  have he : (w+1)^2+w^2=x+1 := by unfold x; grind
  have hg := ratio_cost (k := w*w) hx (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  rw [he]
  have hg' : (x+1)^(b*(w*w)) ≤ 2^b*x^(b*(w*w)) := by
    rw [Nat.mul_comm b,Nat.pow_mul,Nat.pow_mul _ (w*w),← Nat.mul_pow]
    exact Nat.pow_le_pow_left hg _
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd,Nat.pow_add,Nat.pow_add x] at hg'
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hx : 0<x^d)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg'

private theorem weight_tail_aux {w t b u : Nat} (hw : 0<w) (ht : t≤b*(w*w)) (s : Nat) :
    2^u*tally (fun n => (1+b+u)*w≤imbalance t n) s (2^t) ≤ 2^t := by
  let A := (w+1)*w
  have ha : 0<A := Nat.mul_pos (by omega) hw
  have h := Nat.le_trans (digitWeight_tail (u := 1+b+u) (t := t) hw s)
    (Nat.mul_le_mul_left _ (weight_cost_aux hw ht))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.two_pow_pos (1+b))
    (Nat.pow_pos ha : 0<A^t))
  rw [Nat.pow_add _ (1+b),Nat.mul_pow 2,← Nat.mul_assoc 2 (2^b),
    show 2*2^b=2^(1+b) by rw [Nat.pow_add,Nat.pow_one]] at h
  exact Nat.le_trans (Nat.le_of_eq (by unfold A; ac_rfl))
    (Nat.le_trans h (Nat.le_of_eq (by unfold A; ac_rfl)))

theorem narrow_imbalance {a v t : Nat} (ha : 0<a) (hv : a≤v) (ht : t≤32*(v*v)) (s : Nat) :
    2^(a*a)*tally (fun n => 128*(a*v) ≤ imbalance t n) s (2^t) ≤ 2^t := by
  let w := v/a+1
  have hw : 0<w := Nat.succ_pos _
  have h₁ : v≤a*w ∧ a*w≤2*v := by
    unfold w
    rw [Nat.mul_succ]
    have := Nat.mod_add_div v a
    have := Nat.mod_lt v ha
    omega
  have h₂ : t ≤ 32*(a*a)*(w*w) := by
    rw [Nat.mul_assoc 32,Nat.mul_mul_mul_comm a a w w]
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁.1 h₁.1))
  have h₃ : (1+32*(a*a)+a*a)*w ≤ 128*(a*v) := by
    have e := Nat.mul_pos ha ha
    apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 1+32*(a*a)+a*a ≤ 64*(a*a)))
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left a h₁.2))
      (Nat.le_of_eq (by grind))
  apply Nat.le_trans _ (weight_tail_aux (u := a*a) hw h₂ s)
  exact Nat.mul_le_mul_left _ (tally_subset (fun _ e => Nat.le_trans h₃ e) _ _)

def OffBand (t l k u n : Nat) : Prop :=
  digitCount t n < l ∨ k < digitCount t n+256*u ∨ goodTimes t (256*u) n≤64*u

def margin (a v : Nat) := 512*(a*v)

theorem offBand_bound {a v m : Nat} (ha : 0<a) (hv : a≤v) (hm : m≤16*(v*v)) :
    CountBound (OffBand (2*m) (m-margin a v) (m+margin a v) (a*a)) (2^(a*a)) 6
      (2^(2*m+256*(a*a))) := by
  have hi := narrow_imbalance (t := 2*m) ha hv (by omega)
  have h₁ : CountBound (fun n => 128*(a*v)≤imbalance (2*m) n) (2^(a*a)) 2
      (2^(2*m+256*(a*a))) :=
    fun X hx => count_tiles (C := 1) (Nat.two_pow_pos _) (fun s => by rw [Nat.one_mul]; exact hi s)
      X (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hx)
  have h₂ : CountBound (fun n => goodTimes (2*m) (256*(a*a)) n≤64*(a*a)) (2^(a*a)) 4
      (2^(2*m+256*(a*a))) := count_tiles (C := 2) (Nat.two_pow_pos _) (few_good_times _ _)
  apply (h₁.union h₂).mono
  intro n h
  have := Nat.mul_le_mul_left a hv
  unfold OffBand margin at h
  unfold imbalance
  omega

end Collatz
