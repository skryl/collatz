import Collatz.DigitTails

/-!
# Many candidate times have bounded translation

Use R = floor sqrt(e / 2^t), where e is the translation in the
binary prefix identity. In a run of 256u consecutive times, all but
O(2^(-u)) of the inputs have more than 64u times with R < 1000.
The input is counted on a full binary interval. Dependence between
the successive translations is allowed.
-/
namespace Collatz

def goodTimes (t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, n => goodTimes t d n + if remainderRoot (t+d) n < 1000 then 1 else 0

def timeProduct (t : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | d+1, n => timeProduct t d n * if remainderRoot (t+d) n < 1000 then 98 else 100

def timeWeight (t d n : Nat) := timeProduct t d n * (remainderRoot (t+d) n+1000)

theorem remainder_period (t n : Nat) :
    remainderRoot t (n+2^t)=remainderRoot t n := by
  unfold remainderRoot
  rw [(digit_period _ _).2.2]

theorem timeProduct_period (t d n : Nat) :
    timeProduct t d (n+2^(t+d))=timeProduct t d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.pow_succ,show n+2^(t+d)*2=n+2^(t+d)+2^(t+d) by omega,
      timeProduct,timeProduct,ih,ih,remainder_period,remainder_period]

theorem timeWeight_pair (t d n : Nat) :
    timeWeight t (d+1) n + timeWeight t (d+1) (n+2^(t+d)) ≤ 198*timeWeight t d n := by
  unfold timeWeight
  rw [timeProduct,timeProduct,timeProduct_period,remainder_period,← Nat.add_assoc t d 1,
    ← Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm 198]
  apply Nat.mul_le_mul_left
  have := remainder_pair (t+d) n
  split <;> omega

theorem timeWeight_initial (t a : Nat) :
    windowSum (timeWeight t 0) a (2^t) ≤ 1100*2^t := by
  have aux (l : Nat) : windowSum (timeWeight t 0) a l =
      windowSum (remainderRoot t) a l + 1000*l := by
    induction l with
    | zero => simp [windowSum]
    | succ l ih =>
      rw [windowSum,windowSum,ih,Nat.mul_succ]
      simp only [timeWeight,timeProduct,Nat.one_mul,Nat.add_zero]
      omega
  rw [aux]
  have := remainder_bound t a
  omega

theorem timeWeight_bound (t d a : Nat) :
    windowSum (timeWeight t d) a (2^(t+d)) ≤ 198^d*(1100*2^t) := by
  induction d with
  | zero => simpa using timeWeight_initial t a
  | succ d ih =>
    have h := windowSum_pairs (a := 1) (b := 198) (c := 0) (L := 2^(t+d))
      (f := timeWeight t d) (g := timeWeight t (d+1))
      (fun i => by rw [Nat.one_mul,Nat.add_zero]; exact timeWeight_pair _ _ _) a
    rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at h
    rw [← Nat.add_assoc,Nat.pow_succ',Nat.pow_succ' (m := 198),Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ ih)

theorem timeProduct_formula (t d n : Nat) :
    goodTimes t d n≤d ∧ timeProduct t d n = 98^(goodTimes t d n)*100^(d-goodTimes t d n) := by
  induction d with
  | zero => simp [goodTimes,timeProduct]
  | succ d ih =>
    rw [timeProduct,goodTimes,ih.2]
    split
    · refine ⟨by omega,?_⟩
      rw [show d+1-(goodTimes t d n+1)=d-goodTimes t d n by omega,
        Nat.pow_succ 98 (goodTimes t d n)]
      ac_rfl
    · refine ⟨by omega,?_⟩
      rw [Nat.add_zero,show d+1-goodTimes t d n=d-goodTimes t d n+1 by omega,
        Nat.pow_succ 100 (d-goodTimes t d n),Nat.mul_assoc]

private theorem prod_threshold {t u n : Nat} (h : goodTimes t (256*u) n≤64*u) :
    2^u*99^(256*u)*1000 ≤ timeWeight t (256*u) n := by
  have e : 2*99^256 ≤ 98^64*100^192 := by decide +kernel
  have g := Nat.pow_le_pow_left e u
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at g
  unfold timeWeight
  rw [(timeProduct_formula _ _ _).2]
  apply Nat.mul_le_mul _ (by omega)
  apply Nat.le_trans g
  let k := goodTimes t (256*u) n
  have a : 98^(64*u)=98^k*98^(64*u-k) := by rw [← Nat.pow_add]; congr 1; unfold k; omega
  have b : 100^(256*u-k)=100^(64*u-k)*100^(192*u) := by
    rw [← Nat.pow_add]; congr 1; unfold k; omega
  change _ ≤ 98^k*100^(256*u-k)
  rw [a,b,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem few_good_times (t u a : Nat) :
    2^u*tally (fun n => goodTimes t (256*u) n≤64*u) a (2^(t+256*u)) ≤
      2*2^(t+256*u) := by
  have h := Nat.le_trans (windowSum_markov (fun n h => prod_threshold (t := t)
    (u := u) (n := n) h) a (2^(t+256*u))) (timeWeight_bound t (256*u) a)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<99))
    (by decide : 0<1000) : 0<99^(256*u)*1000)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h ?_)
  rw [show (198 : Nat) = 99*2 by decide,Nat.mul_pow,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 1100≤1000*2)))
  exact Nat.le_of_eq (by ac_rfl)

end Collatz
