import Collatz.ClockTransfer

/-!
# Why a larger common deadline cannot give a power saving

The obstruction is already present in the component of 1. ClockBreak
records two inputs that differ in their relation to at least one of
the three phases of the known cycle. If the graph is connected it
records precisely the adjacent inputs that never meet at equal times.
-/
namespace Collatz

private theorem phase_sizes {u v p : Nat} (hu : 4≤u) (hp : 4≤p) (hv : v=u^p) :
    3*u≤v ∧ 3*u*(3*u)+12≤2^(v*v) := by
  have he : u*u≤v := by
    rw [hv,← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right u hu
  have h₂ := Nat.mul_le_mul (show 4*u≤v by omega) (show 4*u≤v by omega)
  have h₃ : v*v≤2^(v*v) := Nat.le_of_lt Nat.lt_two_pow_self
  rw [Nat.mul_mul_mul_comm] at h₂
  rw [Nat.mul_mul_mul_comm]
  omega

private theorem phase_arith {p u v C X : Nat} (hu : 4≤u) (hv : 0<v) (hv' : v=u^p) :
    u*((2*(3*u*v)+1)*(8*(3*u*(3*u)+12)*C*X)) ≤ u^(p+4)*(720*C*X) := by
  have hu₁ : 1≤u*v := Nat.mul_pos (by omega) hv
  have hu₂ := Nat.mul_le_mul hu hu
  have hh : 2*(3*u*v)+1≤9*(u*v) := by rw [Nat.mul_assoc 3]; omega
  have ht : 8*(3*u*(3*u)+12)≤8*(10*(u*u)) := by rw [Nat.mul_mul_mul_comm]; omega
  calc
    _ ≤ u*((9*(u*v))*(8*(10*(u*u))*C*X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)))
    _ = _ := by rw [Nat.pow_add,← hv']; grind

theorem clock_growth {p : Nat} (hp : 4≤p) (he : LogSaving p ClockBreak) :
    ∃ D M, CanGrow (Phase 0) p D M := by
  obtain ⟨C,M,hC⟩ := he
  refine ⟨232+720*C,M+4,?_⟩
  intro u hu N Y hn hy
  let v := u^p
  have hv : v=u^p := rfl
  have heq : u^(2*p)=v*v := by rw [Nat.mul_comm 2 p,Nat.pow_mul,Nat.pow_two,hv]
  rw [heq] at hy ⊢
  let X := Y*2^(16*(v*v))/3^(8*(v*v)+3*u*v)
  have hg := hC u (by omega)
  rw [heq] at hg
  obtain ⟨hv₁,hv₂⟩ := phase_sizes (by omega : 4≤u) hp hv
  obtain ⟨ha,hX,hB,hL⟩ := growth_bounds (X := X) hv₁ hy rfl
  have hL' : 2^(v*v)*2^(16*(v*v))≤X*3^(8*(v*v)-3*u*v) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) hL
  have hb : u*tally (BandVisit ClockBreak (3*u) v) 0 X ≤ 720*C*X := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<u) : 0<u^(p+4))
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left u (band_bound hg hv₁ hv₂ ha hL'))
      (phase_arith (by omega) (by omega) hv)
  have ht := atypical_bound (by omega : 0<3*u) (by omega : 0<v) X hB
  have hd : u*tally (ClockDiscard (3*u) v) 0 X ≤ (232+720*C)*X := by
    apply Nat.le_trans (Nat.mul_le_mul_left u (tally_either
      (P := ClockDiscard (3*u) v) (Q := Atypical (3*u) v) (R := BandVisit ClockBreak (3*u) v)
      (fun _ e => e) _ _))
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : u≤3*u)) ht) hb
  have h := phase_compare (Nat.dvd_mul_right 3 u) hn (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hy)
    ha (X := X) rfl
  refine ⟨X,hX,Nat.le_trans (Nat.mul_le_mul_left _ h) ?_⟩
  rw [Nat.mul_add,← Nat.mul_assoc u (tally _ _ _)]
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.mul_le_mul_right _ hd) (Nat.le_of_eq (by ac_rfl))

theorem clock_obstruction (hd : LowerDensity (Linked 1)) {p : Nat} (hp : 4≤p) :
    ¬ LogSaving p ClockBreak := by
  intro he
  obtain ⟨_,_,hg⟩ := clock_growth hp he
  have h : RelativeCells (fun n => ¬ Phase 0 n) :=
    (phase_cells hd 1).mono (fun _ g e => by have := g.unique e; omega)
  exact no_growth (phase_cells hd 0).dyadic h hg

def NeverTogether (n : Nat) : Prop := ¬ SameClock n (n+1)

theorem never_no_saving (hd : LowerDensity (Linked 1)) {p : Nat} (hp : 4≤p) :
    ¬ LogSaving p NeverTogether :=
  fun h => clock_obstruction hd hp (h.subset (fun _ e => e.apart))

theorem deadline_no_saving (hd : LowerDensity (Linked 1)) {p : Nat} (hp : 4≤p)
    (deadline : Nat → Nat) : ¬ LogSaving p (fun n => Separate (deadline n) 1 n) :=
  fun h => never_no_saving hd hp (h.subset (fun _ e g => e ⟨_,g⟩))

theorem never_upper :
    ∃ C : Nat, ∀ H : Nat, 0<H → CountBound NeverTogether H C (2^(H*H)) := by
  obtain ⟨C,hC⟩ := pair_square
  refine ⟨2*(C+1),fun H hH => count_tiles (Nat.two_pow_pos _) (fun a => ?_)⟩
  rw [Nat.mul_comm (C+1)]
  apply Nat.le_trans _ (hC H hH 1 a)
  exact Nat.mul_le_mul_left _ (tally_subset (fun _ e g => e ⟨_,g⟩) _ _)

end Collatz
