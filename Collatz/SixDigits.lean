import Collatz.ParityCells

/-!
# Passing the finite parity check to arbitrary residues

The t-th parity depends only on the first t+1 low bits.
Consequently each positive entry in the table is a witness for
every lift of its four coefficients.
-/
namespace Collatz

theorem digit_bit_period (t n : Nat) :
    digitEnd t (n+2^(t+1))%2=digitEnd t n%2 := by
  have h := next_bit t n
  have h' := next_bit t (n+2^t)
  rw [show n+2^(t+1)=n+2^t+2^t by rw [Nat.pow_succ]; omega]
  omega

theorem digit_bit_residue (t n : Nat) :
    digitEnd t (n%2^(t+1))%2=digitEnd t n%2 := by
  have h (k : Nat) :
      digitEnd t (n%2^(t+1)+2^(t+1)*k)%2=digitEnd t (n%2^(t+1))%2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,digit_bit_period,ih]
  have he := h (n/2^(t+1))
  rw [Nat.mod_add_div] at he
  exact he.symm

theorem digit_bit_congr {t n x y : Nat} (h : x%2^n=y%2^n) (ht : t<n) :
    digitEnd t x%2=digitEnd t y%2 := by
  have hd := Nat.pow_dvd_pow 2 ht
  rw [← digit_bit_residue t x,← digit_bit_residue t y,
    ← Nat.mod_mod_of_dvd x hd,h,Nat.mod_mod_of_dvd y hd]

def ParityCell.reduce (s : ParityCell) (m : Nat) : ParityCell :=
  ⟨s.a%m,s.c%m,s.b%m,s.d%m⟩

theorem mem_parityCells {a c b d : List Nat} {s : ParityCell}
    (ha : s.a∈a) (hc : s.c∈c) (hb : s.b∈b) (hd : s.d∈d) : s∈parityCells a c b d :=
  List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hc,
    List.mem_flatMap.mpr ⟨_,hb,List.mem_map.mpr ⟨_,hd,rfl⟩⟩⟩⟩

private theorem residue_lift (x : Nat) {m : Nat} (h : 0<m) :
    x%(m*2) ∈ [x%m,x%m+m] := by
  have hx := Nat.mod_lt x (by omega : 0<m*2)
  have hc := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right m 2)
  by_cases he : x%(m*2)<m
  · rw [Nat.mod_eq_of_lt he] at hc
    exact List.mem_cons.mpr (.inl hc)
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt he),Nat.mod_eq_of_lt (by omega)] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem ParityCell.mem_lifts (s : ParityCell) (t : Nat) :
    s.reduce (2^(t+1)) ∈ (s.reduce (2^t)).lifts (2^t) := by
  rw [Nat.pow_succ]
  exact mem_parityCells (residue_lift s.a (Nat.two_pow_pos _)) (residue_lift s.c (Nat.two_pow_pos _))
    (residue_lift s.b (Nat.two_pow_pos _)) (residue_lift s.d (Nat.two_pow_pos _))

def ParityCell.Quiet (s : ParityCell) : Prop :=
  ∀ t, t<6 → ∀ y, digitEnd t (s.a*y+s.c)%2=digitEnd t y%2 ∨
    digitEnd t (s.b*y+s.d)%2=digitEnd t y%2

theorem ParityCell.Quiet.no_hit {s : ParityCell} (h : s.Quiet) {t : Nat} (ht : t<6) :
    (s.reduce (2^(t+1))).found t=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp he
  have eq (a c : Nat) :
      digitEnd t (a%2^(t+1)*y+c%2^(t+1))%2=digitEnd t (a*y+c)%2 := by
    apply digit_bit_congr (n := t+1) _ (by omega)
    simp [Nat.add_mod,Nat.mul_mod]
  simp only [hit,reduce,eq,Bool.and_eq_true,bne_iff_ne] at hy
  exact (h t ht y).elim hy.1 hy.2

theorem ParityCell.Quiet.descend {s : ParityCell} (h : s.Quiet)
    (k t : Nat) (hkt : t+k=5) (he : test k t (s.reduce (2^(t+1)))=true) :
    s.b%32=1 ∧ s.d%32=0 := by
  induction k generalizing t with
  | zero =>
    have ht : t=5 := by omega
    subst t
    rw [test,h.no_hit (by decide : 5<6),Bool.or_false] at he
    simp only [Bool.and_eq_true,beq_iff_eq,reduce] at he
    omega
  | succ k ih =>
    rw [test,h.no_hit (by omega : t<6),Bool.false_or] at he
    exact ih (t+1) (by omega) (List.all_eq_true.mp he _ (s.mem_lifts (t+1)))

theorem six_digits {s : ParityCell} (ha : s.a%8=1 ∨ s.a%8=3)
    (hb : s.b%8=1 ∨ s.b%8=3) (hc : s.c%2=1) (hd : s.d%2=0)
    (h : s.Quiet) : s.b%32=1 ∧ s.d%32=0 := by
  have hr : s.reduce (2^(2+1)) ∈ parityRoots := by
    apply mem_parityCells <;> simp [ParityCell.reduce] <;> omega
  exact h.descend 3 2 rfl (List.all_eq_true.mp parity_table _ hr)

end Collatz
