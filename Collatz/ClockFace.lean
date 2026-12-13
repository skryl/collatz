import Collatz.RankFrequency
import Collatz.Outliers

/-!
# Agreement with the three phases of the known cycle

Two labels can be connected even if their ordinary clocks never
agree. At each time the positions of 1, 4 and 2 are distinct.
A vertex in the component of 1 agrees with exactly one of these
three clocks. This gives a test for the contribution from phase
differences to any bound based on simultaneous mergers.
-/
namespace Collatz

def SameClock (x y : Nat) : Prop := ∃ t, steps t x=steps t y

theorem SameClock.refl (x : Nat) : SameClock x x := ⟨0,rfl⟩

theorem SameClock.symm {x y : Nat} (h : SameClock x y) : SameClock y x := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,e.symm⟩

theorem SameClock.trans {x y z : Nat} (h : SameClock x y) (g : SameClock y z) :
    SameClock x z := by
  obtain ⟨t,e⟩ := h
  obtain ⟨s,f⟩ := g
  refine ⟨t+s,?_⟩
  rw [steps_add,e,← steps_add,Nat.add_comm,steps_add,steps_add,f]

theorem SameClock.linked {x y : Nat} (h : SameClock x y) (hx : 0<x) (hy : 0<y) :
    Linked x y := by
  obtain ⟨t,e⟩ := h
  exact same_component_of_agreement hx hy e

theorem sameClock_shift (t x y : Nat) :
    SameClock (steps t x) (steps t y) ↔ SameClock x y := by
  constructor
  · rintro ⟨s,e⟩
    exact ⟨t+s,by rw [steps_add,steps_add,e]⟩
  · rintro ⟨s,e⟩
    exact ⟨s,by rw [← steps_add,← steps_add,Nat.add_comm,steps_add,steps_add,e]⟩

theorem SameClock.step {x y : Nat} (h : SameClock x y) : SameClock (step x) (step y) :=
  (sameClock_shift 1 x y).mpr h

def Phase (j n : Nat) : Prop := SameClock n (steps j 1)

def ClockBreak (n : Nat) : Prop := ∃ j, Changes (Phase j) n

theorem cycle_three (t : Nat) : steps (t+3) 1=steps t 1 := by
  rw [Nat.add_comm,steps_add,show steps 3 1=1 by rfl]

theorem cycle_reduce (t : Nat) : steps t 1=steps (t%3) 1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t<3
    · rw [Nat.mod_eq_of_lt ht]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3≤t by omega)
      rw [Nat.add_comm] at hk
      rw [hk,cycle_three,ih k (by omega),show (k+3)%3=k%3 by omega]

theorem cycle_equal_iff {i j : Nat} : steps i 1=steps j 1 ↔ i%3=j%3 := by
  rw [cycle_reduce i,cycle_reduce j]
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with a|a|a <;>
    rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with b|b|b <;>
    rw [a,b] <;> decide

theorem phase_shift (j t n : Nat) :
    Phase (j+t) (steps t n) ↔ Phase j n := by
  unfold Phase
  rw [steps_add,sameClock_shift]

theorem phase_period {i j : Nat} (h : i%3=j%3) (n : Nat) : Phase i n ↔ Phase j n := by
  unfold Phase
  rw [cycle_equal_iff.mpr h]

theorem Phase.unique {i j n : Nat} (h : Phase i n) (g : Phase j n) : i%3=j%3 := by
  obtain ⟨t,e⟩ := SameClock.trans (SameClock.symm h) g
  rw [← steps_add,← steps_add,cycle_equal_iff] at e
  omega

theorem phase_iff {n : Nat} (hn : 0<n) : (∃ j, Phase j n) ↔ Reaches n 1 := by
  constructor
  · rintro ⟨j,h⟩
    have h₁ := (steps_reach j 1).linked (by decide)
    exact (linked_one_iff hn).mp ((SameClock.linked h hn h₁.pos.2).trans h₁.symm)
  · intro h
    obtain ⟨t,e⟩ := h.atTime
    refine ⟨2*t,t,?_⟩
    rw [e,← steps_add]
    exact (cycle_equal_iff (i := 0) (j := 2*t+t)).mpr (by omega)

theorem phase_step (j x : Nat) : Phase (j+1) (step x) ↔ Phase j x := phase_shift j 1 x

theorem phase_at_double (j x : Nat) : Phase j (2*x) ↔ Phase (j+1) x := by
  simpa only [step_double] using (phase_step j (2*x)).symm

theorem phase_eight {i : Nat} (hi : 3 ∣ i) (j n : Nat) :
    Phase j (2^i*n) ↔ Phase j n := by
  have h := phase_shift j i (2^i*n)
  rw [steps_halve] at h
  exact h.symm.trans (phase_period (i := j+i) (j := j) (by omega) n)

theorem SameClock.phases {x y : Nat} (h : SameClock x y) (j : Nat) : Phase j x ↔ Phase j y :=
  ⟨fun e => h.symm.trans e, fun e => h.trans e⟩

theorem ClockBreak.apart {n : Nat} (h : ClockBreak n) : ¬ SameClock n (n+1) := by
  obtain ⟨j,h⟩ := h
  exact fun e => h (e.phases j)

theorem break_sparse : UniformlySparse ClockBreak := by
  intro d
  obtain ⟨B,N,H⟩ := pair_deadline 1 d
  refine ⟨N,fun a n hn => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d ?_) (H a n hn)⟩
  exact tally_subset (fun _ h g => h.apart ⟨B,g⟩) _ _

theorem phase_agree {n : Nat} (h : ¬ ClockBreak n) (j : Nat) : Phase j n ↔ Phase j (n+1) :=
  Classical.byContradiction fun e => h ⟨j,e⟩

theorem phase_six (j a : Nat) (h : ¬ ClockBreak (2*a)) : Phase j (6*a+4) ↔ Phase j a := by
  have he : step (2*a+1)=6*a+4 := by rw [step_odd]; omega
  rw [← he,← (phase_period (i := j+2+1) (j := j) (by omega) (step _)),
    phase_step,← phase_agree h,phase_at_double]
  exact phase_period (by omega) _

end Collatz
