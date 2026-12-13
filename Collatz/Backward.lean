import Std

/-!
The backward carry in the eight-term argument of notes/Eight.md.
Phases have a common integer scale. D is the shift at a gap of three,
E the magnitude of the shift at a gap of two, and W the full width.
-/
namespace Collatz

def LowArc (D E W x : Int) : Prop :=
  (0 ≤ x ∧ x ≤ W-E) ∨
  (D ≤ x ∧ x ≤ D+(W-E)) ∨
  (2*D ≤ x ∧ x ≤ 2*D+(W-E))

theorem low_before_drop {D E W x : Int} (h : W < 2*E-2*D)
    (hd : 0 < D) (hx : LowArc D E W x) : x < E := by
  unfold LowArc at hx
  omega

theorem low_after_shift {D E W x : Int} (h : W < 3*D)
    (hy : x+D ≤ W) (hx : LowArc D E W x) : LowArc D E W (x+D) := by
  unfold LowArc at *
  omega

/-- At least one of the next three possible returns lies in the arc. -/
theorem short_returns {D E W x : Int} (hd : 0 < D) (he : D ≤ E) (hw : E ≤ W)
    (hx : 0 ≤ x) (hu : x ≤ W) :
    (0 ≤ x-E ∧ x-E ≤ W) ∨ (0 ≤ x+D ∧ x+D ≤ W) ∨
    (0 ≤ x+D-E ∧ x+D-E ≤ W) := by omega

/-- A suffix of signed swap counts, recording its first phase,
first digit and normalized total. A gap of five supplies
a factor of 27 in the following total. -/
inductive Backward (D E W : Int) : Int → Int → Int → Prop
  | last {x b : Int} (hb : b.natAbs ≤ 8) :
      Backward D E W x b b
  | two {x y b f n : Int} (hb : b.natAbs ≤ 8) (hx : x ≤ W) (hy : 0 ≤ y)
      (step : y = x-E) (tail : Backward D E W y f (3*n)) :
      Backward D E W x b (b+4*n)
  | three {x y b f n : Int} (hb : b.natAbs ≤ 8) (hy : y ≤ W)
      (step : y = x+D) (tail : Backward D E W y f (9*n)) :
      Backward D E W x b (b+8*n)
  | long {x y b f n a : Int} (hb : b.natAbs ≤ 8)
      (tail : Backward D E W y f (27*n)) :
      Backward D E W x b (b+a*n)

theorem backward_bound {D E W x b p : Int}
    (hd : 0 < D) (hw : W < 3*D) (hs : W < 2*E-2*D)
    (h : Backward D E W x b p) :
    b.natAbs ≤ 8 ∧ p.natAbs ≤ 16 ∧ (LowArc D E W x → p = b) := by
  induction h with
  | last hb => exact ⟨hb, by omega, fun _ => rfl⟩
  | @two x y b f n hb hx hy step _ ih =>
    have a : LowArc D E W y := Or.inl ⟨hy, by omega⟩
    have := ih.2.2 a
    refine ⟨hb, by omega, ?_⟩
    intro h
    have := low_before_drop hs hd h
    omega
  | @three x y b f n hb hy step _ ih =>
    refine ⟨hb, by omega, ?_⟩
    intro h
    subst y
    have := ih.2.2 (low_after_shift hw hy h)
    omega
  | @long x y b f n a hb _ ih =>
    have : n = 0 := by omega
    subst n
    simp [hb]
    omega

theorem backward_digit {D E W x b p : Int}
    (hd : 0 < D) (hw : W < 3*D) (hs : W < 2*E-2*D)
    (h : Backward D E W x b p) (hx : LowArc D E W x)
    (hp : 3 ∣ p) : 3 ∣ b :=
  (backward_bound hd hw hs h).2.2 hx ▸ hp

/-- Ternary elimination, from the greatest phase down to the least. -/
theorem descending_dvd {N : Nat} (c : Nat → Int)
    (row : ∀ i < N, (∀ j, i < j → j < N → 3 ∣ c j) → 3 ∣ c i)
    {i : Nat} (hi : i < N) : 3 ∣ c i := by
  apply row i hi
  intro j h hj
  exact descending_dvd c row hj
termination_by N-i

/-- If the collision argument can be applied again after division by
three, a second application already forces all the coefficients to vanish. -/
theorem eight_zero {z : Int} (h : z.natAbs ≤ 8)
    (f : 3 ∣ z) (g : 3 ∣ z/3) : z = 0 := by omega

end Collatz
