import Collatz.GoodTimes
import Collatz.ScaleTransfer

/-!
# Selecting the stopping time separately for each input

A column carries a color through repeated halving, then any good
row can carry it through the range of candidate odd counts. An input
that defeats this comparison must spoil every good row. Averaging
over rows therefore costs only a constant, even for a long column.
-/
namespace Collatz

open scoped Classical

def columnHit (F : Nat → Prop) (t k D n : Nat) : Prop :=
  ∃ d, 0≤d ∧ d≤D ∧ Nearby F 12 (scaled (2^(t+d)) n k)

def rowHit (F : Nat → Prop) (t l k d n : Nat) : Prop :=
  ∃ j, l≤j ∧ j≤k ∧ Nearby F 1000001 (scaled (2^(t+d)) n j)

def shiftGood (t d n : Nat) : Prop := remainderRoot (t+d) n<1000

theorem scaled_halve (t n k : Nat) :
    scaled (2^(t+1)) n k = scaled (2^t) n k / 2 := by
  unfold scaled
  rw [Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem CopiesExcept.halve {P E : Nat → Prop} (h : CopiesExcept P E)
    {a : Nat} (he : ¬ E (2*(a/2))) (hp : P a) : P (a/2) := by
  obtain ⟨hl,hr⟩ := h _ he
  rcases Nat.mod_two_eq_zero_or_one a with i|i
  · exact hl.mp (by rwa [show 2*(a/2)=a by omega])
  · exact hr.mp (by rwa [show 2*(a/2)+1=a by omega])

theorem CopiesExcept.column {P E : Nat → Prop} (h : CopiesExcept P E)
    {t n k m D : Nat} (hc : ¬ columnHit (Fault P E) t k D n)
    (hl : scaled (2^t) n k ≤ m) (hu : m ≤ scaled (2^t) n k+2)
    (hm : P m) (d : Nat) (hd : d≤D) : P (scaled (2^(t+d)) n k) := by
  induction d with
  | zero =>
    exact (quiet_interval (z := scaled (2^t) n k) (r := 12) (P := P) (E := E)
      (fun e => hc ⟨0,by omega,hd,e⟩) hl (by omega)).1.mp hm
  | succ d ih =>
    rw [← Nat.add_assoc,scaled_halve]
    apply h.halve _ (ih (by omega))
    intro he
    apply hc
    refine ⟨d+1,by omega,hd,0,by decide,.inr ?_⟩
    rwa [← Nat.add_assoc,scaled_halve,Nat.add_zero]

theorem shiftGood.bound {t d n : Nat} (h : shiftGood t d n) :
    digitShift (t+d) n < 1000000*2^(t+d) := by
  unfold shiftGood remainderRoot at h
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt _) (Nat.mul_le_mul h h)

theorem CopiedColor.row {P E S : Nat → Prop} (h : CopiedColor S P E)
    {t l k d n : Nat} (hr : ¬ rowHit (Fault P E) t l k d n)
    (hg : shiftGood t d n)
    (hl : l≤digitCount (t+d) n) (hu : digitCount (t+d) n≤k)
    (hp : P (scaled (2^(t+d)) n k)) : S n := by
  have hb := h.descend (r := 1000001) (by decide) (Nat.two_pow_pos _) hu
    (fun j hj hj' e => hr ⟨j,Nat.le_trans hl hj,hj',e⟩) hp
  obtain ⟨hx,hy⟩ := endpoint_close hg.bound
  have he : ¬ Nearby (Fault P E) 1000001 (scaled (2^(t+d)) n (digitCount (t+d) n)) :=
    fun e => hr ⟨_,hl,hu,e⟩
  have hm := (quiet_interval he hx (by omega)).1.mpr hb
  exact (h.inv.digits _ _).mp (h.inner _ hm)

theorem digitCount_later (t d n : Nat) : digitCount t n ≤ digitCount (t+d) n ∧
    digitCount (t+d) n ≤ digitCount t n+d := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc,digitCount]; omega

/-- Transpose the good time count. Each good time of a label in R
can be charged to one bad row at that time. -/
theorem goodTime_charge {R : Nat → Prop} {B : Nat → Nat → Prop} {W C X t D : Nat}
    (bad : ∀ d, d<D → W*tally (B d) 0 X≤C)
    (charge : ∀ n, R n → ∀ d, d<D → shiftGood t d n → B d n) :
    W*windowSum (fun n => if R n then goodTimes t D n else 0) 0 X ≤ D*C := by
  induction D with
  | zero =>
    have e (x : Nat) : windowSum (fun n => if R n then goodTimes t 0 n else 0) 0 x=0 := by
      induction x with
      | zero => rfl
      | succ x ih => rw [windowSum,ih]; simp [goodTimes]
    rw [e,Nat.mul_zero,Nat.zero_mul]; exact Nat.le_refl _
  | succ D ih =>
    have g (x : Nat) : windowSum (fun n => if R n then goodTimes t (D+1) n else 0) 0 x ≤
        windowSum (fun n => if R n then goodTimes t D n else 0) 0 x + tally (B D) 0 x := by
      induction x with
      | zero => simp [windowSum,tally]
      | succ x ih =>
        rw [windowSum,windowSum,tally_add _ _ x 1,tally_one,Nat.zero_add]
        by_cases hr : R x
        · rw [ite_eq_left hr,ite_eq_left hr,goodTimes]
          by_cases hg : remainderRoot (t+D) x<1000
          · rw [ite_eq_left hg,ite_eq_left (charge x hr D (by omega) hg)]
            omega
          · rw [ite_eq_right hg]; omega
        · rw [ite_eq_right hr,ite_eq_right hr]; omega
    have h := ih (fun d hd => bad d (by omega)) (fun n hn d hd => charge n hn d (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (g X))
    rw [Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add h (bad D (by omega))

theorem many_rows {R : Nat → Prop} {B : Nat → Nat → Prop} {W C X t u : Nat}
    (hu : 0<u) (good : ∀ n, R n → 64*u≤goodTimes t (256*u) n)
    (bad : ∀ d, d<256*u → W*tally (B d) 0 X≤C)
    (charge : ∀ n, R n → ∀ d, d<256*u → shiftGood t d n → B d n) :
    W*tally R 0 X ≤ 4*C := by
  have h := goodTime_charge bad charge
  have hit (n : Nat) (hn : R n) :
      64*u≤(if R n then goodTimes t (256*u) n else 0) := by
    rw [ite_eq_left hn]
    exact good n hn
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<64) hu)
  rw [Nat.mul_left_comm,← Nat.mul_assoc (64*u) 4,show 64*u*4=256*u by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left W (windowSum_markov hit 0 X)) h

end Collatz
