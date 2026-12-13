import Collatz.ClockMass
import Collatz.RateCriterion

/-!
# The ordinary phase across a change of scale

A ternary step advances the ordinary phase by one. Starting from
the top of the candidate band we undo one phase per level. At the
actual endpoint this cancels the dependence on the odd count.
-/
namespace Collatz

theorem digit_clock (t n : Nat) : digitEnd t n=steps (t+digitCount t n) n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [digitEnd,digitCount]
    rcases Nat.mod_two_eq_zero_or_one (digitEnd t n) with h|h
    · rw [show t+1+(digitCount t n+digitEnd t n%2)=t+digitCount t n+1 by omega,
        steps_add,← ih,(short_even h).2]
    · rw [show t+1+(digitCount t n+digitEnd t n%2)=t+digitCount t n+2 by omega,
        steps_add,← ih,(short_odd (by omega : digitEnd t n%2≠0)).2]

theorem phase_quiet {r z n : Nat} (h : ¬ Nearby ClockBreak r z)
    (hl : z≤n) (hu : n<z+r) (j : Nat) : Phase j n ↔ Phase j z := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hc : tally (Changes (Phase j)) z r = 0 :=
    tally_zero (fun k hk e => h ⟨k,hk,j,e⟩)
  exact constant_color hc (by omega)

theorem phase_third {r z w j : Nat} (hr : 12≤r) (hl : 3*z≤w) (hu : w≤3*z+2)
    (hz : ¬ Nearby ClockBreak r z) (hw : ¬ Nearby ClockBreak r w)
    (h : Phase (j+1) w) : Phase j z := by
  let i := z+(2+4-z%4)%4
  have hi : z≤i ∧ i≤z+3 ∧ i%4=2 := by unfold i; omega
  have hi' := (phase_quiet (n := 3*i+2) hw (by omega) (by omega) _).mpr h
  have hc : SameClock (3*i+2) (step i) := by
    refine ⟨1,?_⟩
    change step (3*i+2)=step (step i)
    rw [show i=2*(2*(i/4)+1) by omega,step_double,step_odd,
      show 3*(2*(2*(i/4)+1))+2=2*(3*(2*(i/4)+1)+1) by omega,step_double]
  exact (phase_quiet hz hi.1 (by omega) _).mp
    ((phase_step _ _).mp ((hc.phases _).mp hi'))

theorem phase_down {r B n t j k : Nat} (hr : 12≤r) (hb : 0<B) (hj : j≤k)
    (h : ∀ i, j≤i → i≤k → ¬ Nearby ClockBreak r (scaled B n i))
    (e : Phase (t+k) (scaled B n k)) : Phase (t+j) (scaled B n j) := by
  induction k with
  | zero => rwa [show j=0 by omega]
  | succ k ih =>
    by_cases he : j=k+1
    · rwa [he]
    obtain ⟨hl,hu⟩ := scaled_step hb n k
    exact ih (by omega) (fun i hi hh => h i hi (by omega))
      (phase_third hr hl hu (h k (by omega) (by omega)) (h (k+1) (by omega) (by omega)) e)

def ClockDiscard (u v n : Nat) : Prop := Atypical u v n ∨ BandVisit ClockBreak u v n

theorem phase_transfer {u v n m : Nat} (hd : 3 ∣ u)
    (h : ¬ ClockDiscard u v n)
    (hl : scaled (2^(16*(v*v))) n (8*(v*v)+u*v) ≤ m)
    (hu : m ≤ scaled (2^(16*(v*v))) n (8*(v*v)+u*v)+2) (hm : Phase 0 m) : Phase 0 n := by
  have ht : ¬ Atypical u v n := fun e => h (.inl e)
  have ha : ¬ BandVisit ClockBreak u v n := fun e => h (.inr e)
  obtain ⟨hq,hq'⟩ := typical_count ht
  have h₃ : 3 ∣ u*v := Nat.dvd_mul_right_of_dvd hd _
  have hm' : Phase (16*(v*v)+(8*(v*v)+u*v)) m := (phase_period (by omega) _).mpr hm
  have htop := (phase_quiet
    (fun e => ha ⟨_,Nat.le_trans hq hq',Nat.le_refl _,e⟩) hl (by omega) _).mp hm'
  have hbottom := phase_down (t := 16*(v*v)) (r := u*u+12) (by omega) (Nat.two_pow_pos _) hq'
    (fun j hj hj' e => ha ⟨j,Nat.le_trans hq hj,hj',e⟩) htop
  obtain ⟨hx,hy⟩ := endpoint_close (typical_shift ht)
  have hp := (phase_quiet (fun e => ha ⟨_,hq,hq',e⟩) hx (by omega) _).mpr hbottom
  rw [digit_clock] at hp
  exact (phase_shift 0 _ _).mp (by rw [Nat.zero_add]; exact hp)

theorem phase_compare {u v N Y X : Nat} (hd : 3 ∣ u) (hn : 0<N) (hy : 0<Y)
    (hab : 3^(8*(v*v)+u*v)≤2^(16*(v*v)))
    (hx : X=Y*2^(16*(v*v))/3^(8*(v*v)+u*v)) :
    loss (Phase 0) N X * Y ≤ loss (Phase 0) N Y * X + tally (ClockDiscard u v) 0 X * (N*Y) := by
  apply loss_compare hn
  intro i hi he
  obtain ⟨hl,hu⟩ := align_grid (Nat.pow_pos (by decide)) hab hy hx hi
  exact phase_transfer hd he hl hu

end Collatz
