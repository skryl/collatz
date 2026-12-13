import Collatz.Returns

/-!
# Replicating neighborhoods of acyclic components

A walk of length d ending at u determines an equality between an
iterate of the root and an iterate of u. When two walks meet, a
nonrepeating root forces their time differences to agree. Congruence
then makes the same two walks meet at a different root.
-/
namespace Collatz

private theorem restrict_mod {m n x y : Nat} (h : x%n=y%n) (hd : m ∣ n) : x%m=y%m := by
  simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (· % m) h

theorem LocalWord.modulus {d x y e : Nat} (w : LocalWord d)
    (h : x%6^(d+e) = y%6^(d+e)) : w.run x % 6^e = w.run y % 6^e := by
  have reduce (n : Nat) : w.run n % 6^e = w.run (n%6^(d+e)) % 6^e := by
    let r := n%6^(d+e)
    let k := n/6^(d+e)
    have hn : r+6^(d+e)*k=n := Nat.mod_add_div _ _
    obtain ⟨a,ha⟩ := w.affine r
    calc
      _ = w.run (r+6^(d+e)*k)%6^e := by rw [hn]
      _ = w.run r%6^e := by
        rw [Nat.pow_add,Nat.mul_assoc,ha,Nat.mul_left_comm a,Nat.add_mul_mod_self_left]
  rw [reduce x,reduce y,h]

private theorem move_pos {u v : Nat} (hp : 0<u ↔ 0<v) (he : u%6=v%6) (p : Move) :
    0 < p.eval u ↔ 0 < p.eval v := by
  cases p with
  | stay => exact hp
  | even => simp only [Move.eval]; omega
  | odd => simp only [Move.eval]; split <;> split <;> omega
  | forward =>
    by_cases h : 0<u
    · exact iff_of_true (step_pos h) (step_pos (hp.mp h))
    · rw [show u=0 by omega,show v=0 by omega]

theorem LocalWord.positive {d x y : Nat} (w : LocalWord d) (hx : 0<x) (hy : 0<y)
    (h : x%6^d=y%6^d) : 0 < w.run x ↔ 0 < w.run y := by
  induction w with
  | nil => exact iff_of_true hx hy
  | @add d w p ih =>
    have hp := ih (restrict_mod h (Nat.pow_dvd_pow _ (by omega)))
    have he := w.modulus (e := 1) h
    rw [Nat.pow_one] at he
    exact move_pos hp he p

private theorem back_step {p : Move} (hp : p=.even ∨ p=.odd) {u : Nat}
    (h : 0 < p.eval u) : step (p.eval u)=u := by
  rcases hp with rfl|rfl
  · exact step_double _
  · simp only [Move.eval] at *
    split at h
    · rename_i he
      simp only [he,ite_true]
      unfold step
      split <;> omega
    · omega

/-- The two clocks for a walk work for every root at which the word
is valid. Steps in opposite directions need not be cancelled. -/
theorem LocalWord.clocks {d : Nat} (w : LocalWord d) :
    ∃ i j, i+j ≤ d ∧ ∀ x, 0 < w.run x → steps i x = steps j (w.run x) := by
  induction w with
  | nil => exact ⟨0,0,by decide,fun _ _ => rfl⟩
  | @add d w p ih =>
    obtain ⟨i,j,hle,H⟩ := ih
    have prev (x : Nat) (hx : 0 < (w.add p).run x) : 0 < w.run x := by
      have := p.bound (w.run x)
      rw [run] at hx
      omega
    by_cases hs : p=.stay
    · subst p
      exact ⟨i,j,by omega,H⟩
    by_cases hf : p=.forward
    · subst p
      refine ⟨i+1,j,by omega,?_⟩
      intro x hx
      rw [steps,H x (prev x hx),run,Move.eval,step_steps]
    · refine ⟨i,j+1,by omega,?_⟩
      intro x hx
      have h : p=.even ∨ p=.odd := by cases p <;> simp_all
      rw [H x (prev x hx),steps,← step_steps,run,back_step h hx]

theorem steps_injective_on_class {x y t : Nat} (he : steps t x=steps t y)
    (hm : x%2^t=y%2^t) : x=y := by
  have aux {a b : Nat} (hab : a ≤ b) (h : steps t a=steps t b) (hm : a%2^t=b%2^t) :
      a=b := by
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm.symm)
    have hbk : b=a+2^t*k := by omega
    obtain ⟨c,hc,_,hf⟩ := steps_affine t a
    rw [hbk,hf] at h
    have hz : k=0 := by
      by_cases hk' : 0<k
      · have := Nat.mul_pos hc hk'; omega
      · omega
    rwa [hz,Nat.mul_zero,Nat.add_zero,eq_comm] at hbk
  rcases Nat.le_total x y with h|h
  · exact aux h he hm
  · exact (aux h he.symm hm.symm).symm

private theorem chart_functional {d x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (nr : NoRepeatThrough (2*d) x) (hm : x%6^(d+2*d)=y%6^(d+2*d))
    {u v b : Nat} (h₁ : Chart d x y u v) (h₂ : Chart d x y u b) : v=b := by
  obtain ⟨w,hw,rfl⟩ := h₁
  obtain ⟨z,hz,rfl⟩ := h₂
  have small := restrict_mod hm (Nat.pow_dvd_pow 6 (by omega : d ≤ d+2*d))
  have hp := w.positive hx hy small
  have hp' := z.positive hx hy small
  rw [hw] at hp
  rw [hz] at hp'
  by_cases hu : 0<u
  · obtain ⟨i,j,hij,h⟩ := w.clocks
    obtain ⟨p,q,hpq,g⟩ := z.clocks
    have h₁ := h x (by omega)
    have h₂ := g x (by omega)
    have clocks : i+q=p+j := by
      apply nr _ _ (by omega) (by omega)
      rw [steps_add,steps_add p,h₁,h₂,hw,hz,← steps_add,← steps_add,Nat.add_comm j]
    apply steps_injective_on_class (t := j+q)
    · have h₃ := h y (hp.mp hu)
      have h₄ := g y (hp'.mp hu)
      calc
        _ = steps (i+q) y := by rw [steps_add,steps_add i,h₃]
        _ = steps (p+j) y := by rw [clocks]
        _ = _ := by rw [Nat.add_comm j,steps_add,steps_add q,h₄]
    · have h₃ := w.modulus hm
      have h₄ := z.modulus hm
      rw [hw] at h₃
      rw [hz] at h₄
      apply restrict_mod (h₃.symm.trans h₄)
      apply Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+q ≤ 2*d))
      rw [show 6=2*3 by rfl,Nat.mul_pow]
      exact Nat.dvd_mul_right _ _
  · omega

theorem matching_of_no_repeat {d x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (nr : NoRepeatThrough (2*d) x) (ns : NoRepeatThrough (2*d) y)
    (hm : x%6^(d+2*d)=y%6^(d+2*d)) : Matching d x y := by
  constructor
  · rintro _ _ ⟨w,rfl,rfl⟩
    exact w.positive hx hy (restrict_mod hm (Nat.pow_dvd_pow 6 (by omega)))
  · intro u v a b hu ha
    constructor
    · rintro rfl; exact chart_functional hx hy nr hm hu ha
    · rintro rfl; exact chart_functional hy hx ns hm.symm hu.symm ha.symm

/-- The original root can now be arbitrarily small. It suffices that
its first 4*r+4 steps contain no repetition. -/
theorem copy_of_no_repeat {x r : Nat} (hx : 0<x) (hn : NoRepeatThrough (2*(2*r+2)) x)
    {N y : Nat} (h : Rich N y) (K : Nat) :
    ∃ z, K < z ∧ Tail N y z ∧ SameBall r x z := by
  let d := 2*r+2
  let m := 6^(d+2*d)
  have hm : 0 < m := Nat.pow_pos (by decide)
  obtain ⟨M,H⟩ := h.window 0 m x 1 hm (by decide)
  obtain ⟨k,hw,ht⟩ := H (M+K+LocalBound (2*d)) (by omega)
  have hz := hw.1
  refine ⟨x+m*k,by omega,ht 0 (by decide),?_⟩
  have hbig : LocalBound (2*d) ≤ x+m*k := by omega
  exact (matching_of_no_repeat hx (by omega) hn (no_repeat_large hbig)
    (Nat.add_mul_mod_self_left x m k).symm).balls hx

/-- Every finite rooted neighborhood of an escaping vertex appears
arbitrarily far out in every component. -/
theorem escaping_copy {x y : Nat} (hx : 0<x) (he : Escapes x) (hy : 0<y) (r K : Nat) :
    ∃ z, K < z ∧ Linked y z ∧ SameBall r x z := by
  obtain ⟨z,hz,ht,hh⟩ := copy_of_no_repeat (r := r) hx
    (fun i j _ _ => no_repeat_iff_escapes.mpr he i j) (rich_zero hy) K
  exact ⟨z,hz,ht.linked,hh⟩

end Collatz
