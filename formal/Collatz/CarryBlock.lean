import Collatz.CarryRegular
import Collatz.CarryReserve
import Collatz.CarryRoute

/-!
# Nominal word and public digit in an adaptive draw

A displacement by two is charged to the last gap of the preceding block.
The summary contains the public ternary digit and, in reserve mode, both
the displacement flag and the total binary cost of this block.
-/

namespace Collatz.Carry.Adaptive
noncomputable section

structure Setup where
  L : ℕ
  A : ℕ
  adm : Admissible L A

namespace Setup
variable (g : Setup)

abbrev q := 3^g.L
abbrev N := (g.A-2).choose (g.L-2)
abbrev B := 6*g.L+2
abbrev R := 2^(g.L-1)
abbrev Digit := ZMod g.q
abbrev Draw := Fin g.N ⊕ (g.Digit × Fin g.R)
abbrev Record := g.Digit ⊕ (g.Digit × Bool × Fin g.B)

theorem qpos : 0 < g.q := by unfold q; positivity
theorem qcop : Nat.Coprime 2 g.q := (show Nat.Coprime 2 3 by decide).pow_right _
theorem qlt : g.q < g.N := g.adm.2.2.1
theorem Npos : 0 < g.N := g.qpos.trans g.qlt
theorem Rpos : 0 < g.R := by unfold R; positivity
theorem Blt : 2*g.B < g.R := g.adm.2.2.2

def plain : Fin g.N → List ℕ := (regular_words g.adm).choose

theorem plain_spec (i : Fin g.N) :
    (g.plain i).length = g.L ∧ (g.plain i).sum = g.A ∧ Positive (g.plain i) := by
  obtain ⟨hl,ha,hp,_⟩ := (regular_words g.adm).choose_spec.2 i
  exact ⟨hl,ha,hp⟩

def flag (y : g.Digit) : Bool := decide (y.val % 3 = 0)

def point (y : g.Digit) := if g.flag y then 4*y.val+1 else y.val

theorem point_unit (y : g.Digit) : g.point y % 3 ≠ 0 := by
  simp only [point,flag,decide_eq_true_eq]
  split <;> omega

def backup (y : g.Digit) : Fin g.R → List ℕ :=
  (reserve_words g.L (g.point y) (g.point_unit y)).choose

theorem backup_spec (y : g.Digit) (i : Fin g.R) :
    (g.backup y i).length = g.L ∧ Positive (g.backup y i) ∧
    (g.backup y i).sum ≤ 6*g.L ∧
    ∃ v : ℕ, 2^(g.backup y i).sum*g.point y = g.q*v + code (g.backup y i) :=
  (reserve_words g.L (g.point y) (g.point_unit y)).choose_spec.2 i

def disp (f : Bool) : ℕ := if f then 2 else 0

def spend (y : g.Digit) (i : Fin g.R) : ℕ :=
  disp (g.flag y) + (g.backup y i).sum

theorem spend_pos (y : g.Digit) (i : Fin g.R) :
    0 < g.spend y i ∧ g.spend y i ≤ g.B := by
  obtain ⟨hl,hp,hb,_⟩ := g.backup_spec y i
  have hL := g.adm.1
  have hs : 0 < (g.backup y i).sum := by
    cases h : g.backup y i with
    | nil => simp [h] at hl; omega
    | cons e w =>
      rw [h,positive_cons] at hp
      rw [List.sum_cons]
      omega
  unfold spend disp B
  split <;> omega

def digit : g.Record → g.Digit
  | .inl d => d
  | .inr p => p.1

def adjust : g.Record → Bool
  | .inl _ => false
  | .inr p => p.2.1

def expense : g.Record → ℕ
  | .inl _ => g.A
  | .inr p => p.2.2.val + 1

def regularAdd (i : Fin g.N) : g.Digit :=
  ((2 : g.Digit)^g.A)⁻¹ * (code (g.plain i) : g.Digit)

def showDraw (x : g.Digit) : g.Draw → g.Record
  | .inl i => .inl (x + g.regularAdd i)
  | .inr p => .inr (p.1, g.flag (p.1-x),
      ⟨g.spend (p.1-x) p.2 - 1, by have h := g.spend_pos (p.1-x) p.2; omega⟩)

def nominal (x : g.Digit) : g.Draw → List ℕ
  | .inl i => g.plain i
  | .inr p => g.backup (p.1-x) p.2

theorem expense_backup (x d : g.Digit) (i : Fin g.R) :
    g.expense (g.showDraw x (.inr (d,i))) = g.spend (d-x) i := by
  exact Nat.sub_add_cancel (g.spend_pos (d-x) i).1

theorem nominal_spec (x : g.Digit) (a : g.Draw) :
    (g.nominal x a).length = g.L ∧ Positive (g.nominal x a) ∧
    g.expense (g.showDraw x a) = disp (g.adjust (g.showDraw x a)) + (g.nominal x a).sum := by
  rcases a with i | ⟨d,i⟩
  · obtain ⟨hl,hs,hp⟩ := g.plain_spec i
    exact ⟨hl,hp,by simp [expense,showDraw,adjust,disp,nominal,hs]⟩
  · obtain ⟨hl,hp,_⟩ := g.backup_spec (d-x) i
    exact ⟨hl,hp,g.expense_backup x d i⟩

theorem expense_le (s : g.Record) : g.expense s ≤ g.A + g.B := by
  cases s with
  | inl d => simp [expense]
  | inr p =>
    have hh := p.2.2.isLt
    simp only [expense]
    omega

def offset (f : Bool) (w : List ℕ) : ℤ :=
  (code w : ℤ) - if f then (2 : ℤ)^w.sum else 0

def noise (x : g.Digit) (a : g.Draw) : ℤ :=
  offset (g.adjust (g.showDraw x a)) (g.nominal x a)

theorem two_unit : IsUnit (2 : g.Digit) := by
  refine ⟨ZMod.unitOfCoprime 2 g.qcop, ?_⟩
  simp

theorem offset_backup (y : g.Digit) (i : Fin g.R) :
    (offset (g.flag y) (g.backup y i) : g.Digit) = 2^(g.spend y i)*y := by
  obtain ⟨v,hv⟩ := (g.backup_spec y i).2.2.2
  have h := congrArg (fun n : ℕ => (n : g.Digit)) hv
  rw [Nat.cast_add, Nat.cast_mul g.q, ZMod.natCast_self, zero_mul, zero_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  unfold offset spend disp
  rw [Int.cast_sub, Int.cast_natCast, ← h]
  unfold point
  cases g.flag y <;> simp [pow_add]
  ring

theorem congruent (x : g.Digit) (a : g.Draw) :
    (g.noise x a : g.Digit) =
      2^(g.expense (g.showDraw x a))*(g.digit (g.showDraw x a) - x) := by
  rcases a with i | ⟨d,i⟩
  · simp only [noise,offset,adjust,showDraw,nominal,expense,digit,regularAdd,
      Bool.false_eq_true, ite_false, sub_zero, Int.cast_natCast,add_sub_cancel_left]
    rw [← mul_assoc,ZMod.mul_inv_of_unit _ (g.two_unit.pow g.A),one_mul]
  · rw [expense_backup]
    exact g.offset_backup (d-x) i

def correction (s : g.Record) : ℤ := -(2^(g.expense s) * (g.digit s).val : ℤ)

theorem divides (x : ℤ) (a : g.Draw) :
    (g.q : ℤ) ∣ 2^(g.expense (g.showDraw x a))*x +
      g.noise x a + g.correction (g.showDraw x a) := by
  rw [← sub_zero (_ + _), ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [correction, Int.cast_zero, Int.cast_add,Int.cast_mul,Int.cast_pow,
     Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val,g.congruent]
  ring

theorem recover_word (x y : g.Digit) (a b : g.Draw)
    (hs : g.showDraw x a = g.showDraw y b)
    (hd : (2:ℤ)^(g.expense (g.showDraw x a)) ∣ g.noise y b - g.noise x a) :
    g.nominal x a = g.nominal y b := by
  obtain ⟨hl,hp,hc⟩ := g.nominal_spec x a
  obtain ⟨hl',hp',hc'⟩ := g.nominal_spec y b
  rw [hs] at hc
  have ht : (g.nominal x a).sum = (g.nominal y b).sum := by omega
  apply code_injective_mod hp hp' (hl.trans hl'.symm) ht
  rw [Nat.modEq_iff_dvd, Int.natCast_pow, Nat.cast_ofNat]
  have hdiv : (2 : ℤ)^(g.nominal x a).sum ∣ 2^(g.expense (g.showDraw x a)) :=
    pow_dvd_pow _ (by rw [hs,hc]; omega)
  replace hd := hdiv.trans hd
  unfold noise offset at hd
  rw [hs, ← ht,sub_sub_sub_cancel_right] at hd
  exact hd

theorem recover (x y : g.Digit) (a b : g.Draw)
    (hs : g.showDraw x a = g.showDraw y b)
    (hd : (2:ℤ)^(g.expense (g.showDraw x a)) ∣ g.noise y b - g.noise x a) :
    g.noise x a = g.noise y b := by
  unfold noise
  rw [hs, g.recover_word _ _ _ _ hs hd]

theorem unique (x : g.Digit) (a b : g.Draw)
    (hs : g.showDraw x a = g.showDraw x b) (hn : g.noise x a = g.noise x b) :
    a = b := by
  have hw := g.recover_word x x a b hs (by rw [hn,sub_self]; exact dvd_zero _)
  rcases a with i | ⟨d,i⟩ <;> rcases b with j | ⟨e,j⟩
  · exact congrArg Sum.inl ((regular_words g.adm).choose_spec.1 hw)
  · cases hs
  · cases hs
  · have hde : d = e := congrArg g.digit hs
    subst e
    have hij : i = j := (reserve_words g.L _ (g.point_unit (d-x))).choose_spec.1 hw
    rw [hij]

def depth := 2 + (g.A + g.B)

theorem depth_pos : 1 ≤ g.depth := by unfold depth; omega

theorem size_noise (x : g.Digit) (a : g.Draw) :
    (2 : ℤ)^(g.expense (g.showDraw x a)) + 2 * |g.noise x a| ≤ (g.q : ℤ)^g.depth := by
  let w := g.nominal x a
  let e := g.expense (g.showDraw x a)
  let m := g.A + g.B
  have he : e ≤ m := g.expense_le _
  have hw : w.sum ≤ m := by
    apply le_trans _ he
    unfold w e
    rw [(g.nominal_spec x a).2.2]
    omega
  have hl : w.length = g.L := (g.nominal_spec x a).1
  have hq : 3 ≤ g.q := by
    have := g.adm.1
    simpa using (Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ g.L by omega))
  have hq' : (3:ℤ) ≤ g.q := by exact_mod_cast hq
  have h1 : (code w : ℤ) ≤ (g.q : ℤ) * 2^m := by
    have h := code_le w
    rw [hl] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw))
  have h2 : (2:ℤ)^w.sum ≤ 2^m := pow_le_pow_right₀ (by decide) hw
  have h3 : (2:ℤ)^e ≤ 2^m := pow_le_pow_right₀ (by decide) he
  have ho : |g.noise x a| ≤ (g.q : ℤ) * 2^m + 2^m := by
    change |(code w : ℤ) - _| ≤ _
    split <;> rw [abs_le] <;> constructor <;> linarith only [h1,h2,
      show (0:ℤ) ≤ g.q*2^m by positivity, show (0:ℤ) ≤ code w by positivity,
      show (0:ℤ) ≤ 2^w.sum by positivity]
  change (2:ℤ)^e + 2 * |g.noise x a| ≤ (g.q : ℤ)^(2+m)
  rw [pow_add]
  calc
    _ ≤ (2*(g.q : ℤ) + 3) * 2^m := by linarith only [ho,h3]
    _ ≤ (g.q : ℤ)^2 * (g.q : ℤ)^m := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · nlinarith only [hq']
      · exact pow_le_pow_left₀ (by decide) (by omega) _

end Setup
end
end Collatz.Carry.Adaptive
