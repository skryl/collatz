import Collatz.DeepCost
import Collatz.TripleResidues
import Collatz.TripleArea

/-!
# A score for the total time and for deep holds

At a positive gap this score pays two per step plus 128 for a
congruence modulo 32, allowing 58 for each actual gap change.
Since there are only two moves in any split of the three bits,
the congruence charge is more than the cost of both moves.
-/
namespace Collatz

private theorem pending_four (n : Nat) (x : Int) :
    4≤pending (n+4) x ↔ x%16=0 := by
  rw [pending,pending,pending,pending]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

noncomputable def Offset.extra (s : Offset) :=
  if s.gap%8=0 then s.delay-4 else 0

instance deepDecidable (s : Offset) : Decidable s.Deep := by
  unfold Offset.Deep
  infer_instance

def Offset.deepMark (s : Offset) : Nat := if s.Deep then 1 else 0

theorem Offset.extra_le (s : Offset) : s.extra ≤ deepCost s.gap := by
  have := s.delay_le
  unfold extra deepCost
  split <;> omega

theorem Offset.extra_hold (s : Offset) (hk : 0<s.gap) (he : s.delta%2=0) :
    s.left.extra + s.right.extra + 2*s.deepMark ≤ 2*s.extra := by
  have hl : s.left.gap=s.gap := by simp [left,he]
  have hr : s.right.gap=s.gap := by simp [right,he]
  simp only [extra,deepMark,Deep,hl,hr,power_mod_thirtytwo]
  by_cases hm : s.gap%8=0
  · simp only [hm,ite_true,true_and]
    have h := order_five hk hm
    obtain ⟨n,hn⟩ : ∃ n, gapOrder s.gap=n+4 := ⟨gapOrder s.gap-4,by omega⟩
    have hf (u : Offset) (hg : u.gap=s.gap) : 4≤u.delay ↔ u.delta%16=0 := by
      rw [delay,hg,ite_eq_right (Nat.ne_of_gt hk),hn,pending_four]
    have ha := hf s.left hl
    have hb := hf s.right hr
    rw [show s.left.delta=s.delta/2 by simp [left,he]] at ha
    rw [show s.right.delta=(3*s.delta+1-3^s.gap)/2 by simp [right,he]] at hb
    have hp : (3:Int)^s.gap%32=1 := by
      have := (power_mod_thirtytwo s.gap).mpr hm
      rw [show (3:Int)^s.gap=((3^s.gap : Nat):Int) by simp]
      omega
    have hd := s.holding hk he
    split <;> omega
  · simp [hm]

noncomputable def Offset.duration (s : Offset) := s.delay+64*s.extra

theorem Offset.duration_le (s : Offset) : s.duration ≤ fullCost s.gap :=
  Nat.add_le_add s.delay_le (Nat.mul_le_mul_left _ s.extra_le)

theorem Offset.duration_hold (s : Offset) (hk : 0<s.gap) (he : s.delta%2=0) :
    s.left.duration + s.right.duration + 2 + 128*s.deepMark ≤ 2*s.duration := by
  have := s.holding hk he
  have := s.extra_hold hk he
  unfold duration
  omega

noncomputable def provision : Nat → Nat
  | 0 => 0
  | k+1 => provision k + (28+56*k - 2*fullSum k)

theorem provision_ge (k : Nat) : 28*k ≤ provision k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [provision]
    have := fullSum_le k
    omega

theorem provision_curve (k : Nat) :
    provision (k+2) + provision k + 2*fullCost (k+1) = 2*provision (k+1) + 56 := by
  have h := fullSum_le (k+1)
  have := fullSum_le k
  rw [provision,provision,fullSum_step] at *
  omega

noncomputable def Offset.timer (s : Offset) :=
  provision s.gap - fullCost s.gap + s.duration

theorem Offset.timer_le (s : Offset) : s.timer ≤ provision s.gap := by
  have := s.duration_le
  have := fullCost_le s.gap
  have := provision_ge s.gap
  unfold timer
  omega

theorem Offset.timer_drop (s : Offset) (hk : 0<s.gap) :
    s.left.timer + s.right.timer + 2 + 128*s.deepMark ≤ 2*s.timer + 58*s.move := by
  by_cases he : s.delta%2=0
  · have hl : s.left.gap=s.gap := by simp [left,he]
    have hr : s.right.gap=s.gap := by simp [right,he]
    have := s.duration_hold hk he
    unfold timer
    rw [hl,hr]
    omega
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [← Nat.add_one] at hk'
    have hl := s.left.timer_le
    have hr := s.right.timer_le
    rw [show s.left.gap=k+2 by simp [left,he,hk']] at hl
    rw [show s.right.gap=k by simp [right,he,hk']] at hr
    have hc := provision_curve k
    have hm : s.deepMark=0 := by
      have hn : ¬s.Deep := fun h => he (by have := h.2; omega)
      simp [deepMark,hn]
    rw [hm,move,ite_eq_right he,show s.timer=provision (k+1) - fullCost (k+1)+s.duration by
      rw [timer,hk']]
    omega

theorem Offset.timer_bound (s : Offset) :
    s.left.timer + s.right.timer + 2 + 128*s.deepMark ≤ 2*s.timer + 58*s.move + 186 := by
  by_cases hk : 0<s.gap
  · have := s.timer_drop hk; omega
  have he (v : Offset) (hv : v.gap≤1) : v.timer≤28 := by
    apply Nat.le_trans v.timer_le
    rcases (show v.gap=0 ∨ v.gap=1 by omega) with e|e <;>
      simp [e,provision,fullSum,totalCost,excessSum]
  have h := s.gap_step
  have := he s.left (by omega)
  have := he s.right (by omega)
  unfold deepMark
  split <;> omega

end Collatz
