import Collatz.Count
import Collatz.PowerGrid

/-!
# Integer formulations of positive upper and lower density

Use the half-open interval [s,s+n). The test may be undecidable.
Thresholds and reciprocal density bounds are natural numbers.
-/

namespace Collatz

open scoped Classical

noncomputable def tally (P : Nat → Prop) (s n : Nat) : Nat :=
  ((List.range' s n).filter (fun a => decide (P a))).length

def UpperDensity (P : Nat → Prop) : Prop :=
  ∃ d : Nat, 0 < d ∧ ∀ N : Nat, ∃ X, N ≤ X ∧ X ≤ d * tally P 0 X

def LowerDensity (P : Nat → Prop) : Prop :=
  ∃ d N : Nat, 0 < d ∧ ∀ X, N ≤ X → X ≤ d * tally P 0 X

/-- Many witnesses between L and a fixed multiple of L at every scale. -/
def Annular (P : Nat → Prop) : Prop :=
  ∃ R : Nat, 0 < R ∧ ∀ L : Nat, 0 < L →
    ∃ xs : List Nat, xs.Nodup ∧ L ≤ xs.length ∧
      ∀ x ∈ xs, L ≤ x ∧ x ≤ R*L ∧ P x

theorem tally_add (P : Nat → Prop) (s m n : Nat) :
    tally P s (m+n) = tally P s m + tally P (s+m) n := by
  simp only [tally, ← List.range'_append_1, List.filter_append, List.length_append]

theorem tally_le (P : Nat → Prop) (s n : Nat) : tally P s n ≤ n := by
  unfold tally
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem tally_zero {P : Nat → Prop} {s n : Nat} (h : ∀ i, i < n → ¬ P (s+i)) :
    tally P s n = 0 := by
  unfold tally
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp ha
  simpa using h i hi

theorem tally_mono (P : Nat → Prop) (s : Nat) {m n : Nat} (hle : m ≤ n) :
    tally P s m ≤ tally P s n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [tally_add]
  omega

theorem tally_list (P : Nat → Prop) (s n : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = tally P s n ∧
      ∀ x ∈ xs, s ≤ x ∧ x < s+n ∧ P x := by
  refine ⟨(List.range' s n).filter (fun x => decide (P x)),
    (List.nodup_range' 1).sublist List.filter_sublist,rfl,?_⟩
  intro x hx
  obtain ⟨hl,hp⟩ := List.mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hl
  simp only [Nat.one_mul] at *
  exact ⟨by omega,by omega,of_decide_eq_true hp⟩

theorem list_le_tally {xs : List Nat} (hn : xs.Nodup) {P : Nat → Prop} {s n : Nat}
    (h : ∀ x ∈ xs, s ≤ x ∧ x < s+n ∧ P x) : xs.length ≤ tally P s n := by
  unfold tally
  apply hn.length_le_of_subset
  intro x hx
  obtain ⟨hl,hu,hp⟩ := h x hx
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x-s,by omega,by rw [Nat.one_mul]; omega⟩,
    decide_eq_true hp⟩

theorem tally_subset {P Q : Nat → Prop} (h : ∀ x, P x → Q x) (s n : Nat) :
    tally P s n ≤ tally Q s n := by
  obtain ⟨xs,hn,hl,hxs⟩ := tally_list P s n
  rw [← hl]
  exact list_le_tally hn (fun x hx => ⟨(hxs x hx).1,(hxs x hx).2.1,h _ (hxs x hx).2.2⟩)

theorem LowerDensity.upper {P : Nat → Prop} (h : LowerDensity P) : UpperDensity P := by
  obtain ⟨d,N,hd,h⟩ := h
  exact ⟨d,hd,fun M => ⟨M+N,by omega,h _ (by omega)⟩⟩

theorem LowerDensity.mono {P Q : Nat → Prop} (h : LowerDensity P) (imp : ∀ x, P x → Q x) :
    LowerDensity Q := by
  obtain ⟨d,N,hd,h⟩ := h
  exact ⟨d,N,hd,fun X hx => Nat.le_trans (h X hx) (Nat.mul_le_mul_left d (tally_subset imp _ _))⟩

theorem LowerDensity.annular {P : Nat → Prop} (h : LowerDensity P) : Annular P := by
  obtain ⟨d,N,hd,H⟩ := h
  let R := 2*d+N
  refine ⟨R,by unfold R; omega,?_⟩
  intro L hL
  have h₁ : N ≤ R*L := Nat.le_trans (by unfold R; omega : N ≤ R) (Nat.le_mul_of_pos_right _ hL)
  have h₂ : d*(L+L) ≤ R*L := by
    rw [show d*(L+L)=2*d*L by grind]
    exact Nat.mul_le_mul_right _ (by unfold R; omega)
  have hl : L+L ≤ tally P 0 (R*L) := Nat.le_of_mul_le_mul_left (Nat.le_trans h₂ (H _ h₁)) hd
  have hh : L ≤ R*L := Nat.le_trans (by omega) (Nat.le_trans hl (tally_le _ _ _))
  obtain ⟨xs,hn,he,hxs⟩ := tally_list P L (R*L-L)
  rw [← Nat.add_sub_of_le hh, tally_add, Nat.zero_add] at hl
  refine ⟨xs,hn,by have := tally_le P 0 L; omega,?_⟩
  intro x hx
  obtain ⟨ha,hb,hc⟩ := hxs x hx
  exact ⟨ha,by omega,hc⟩

theorem Annular.lower {P : Nat → Prop} (h : Annular P) : LowerDensity P := by
  obtain ⟨R,hR,H⟩ := h
  refine ⟨2*(R+1),R+1,by omega,?_⟩
  intro X hX
  let L := X/(R+1)
  have hL : 0 < L := (Nat.le_div_iff_mul_le (Nat.succ_pos R)).mpr (by simpa using hX)
  obtain ⟨xs,hn,hl,hxs⟩ := H L hL
  have hl' : R*L < X := by
    have := Nat.mul_div_le X (R+1)
    rw [Nat.succ_mul] at this
    unfold L
    omega
  have hcount : L ≤ tally P 0 X := Nat.le_trans hl (list_le_tally hn (fun x hx =>
    ⟨Nat.zero_le _,by have := (hxs x hx).2.1; omega,(hxs x hx).2.2⟩))
  calc
    _ ≤ (R+1)*(L+1) := Nat.le_of_lt (Nat.lt_mul_div_succ X (Nat.succ_pos R))
    _ ≤ (R+1)*(2*tally P 0 X) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

theorem UpperDensity.mono {P Q : Nat → Prop} (h : UpperDensity P) (imp : ∀ x, P x → Q x) :
    UpperDensity Q := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,?_⟩
  intro N
  obtain ⟨X,hX,hl⟩ := h N
  exact ⟨X,hX,Nat.le_trans hl (Nat.mul_le_mul_left d (tally_subset imp _ _))⟩

theorem UpperDensity.many {P : Nat → Prop} (h : UpperDensity P) (L : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ L ≤ xs.length ∧ ∀ x ∈ xs, P x := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨X,hX,hl⟩ := h (d*L)
  obtain ⟨xs,hn,he,hxs⟩ := tally_list P 0 X
  exact ⟨xs,hn,by rw [he]; exact Nat.le_of_mul_le_mul_left (Nat.le_trans hX hl) hd,
    fun x hx => (hxs x hx).2.2⟩

theorem Annular.mono {P Q : Nat → Prop} (h : Annular P) (imp : ∀ x, P x → Q x) :
    Annular Q := by
  obtain ⟨R,hR,H⟩ := h
  refine ⟨R,hR,?_⟩
  intro L hL
  obtain ⟨xs,hn,hl,hxs⟩ := H L hL
  exact ⟨xs,hn,hl,fun x hx => ⟨(hxs x hx).1,(hxs x hx).2.1,imp x (hxs x hx).2.2⟩⟩

end Collatz
