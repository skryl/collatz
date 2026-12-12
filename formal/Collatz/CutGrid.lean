import Collatz.CutBlocks

/-!
# A finite potential for the two grid directions

A cell is determined by the right-closed residue of the scaled cut.
The two tables are encoded as base-eight digits, least significant
digit first. Checking all 864 refinements uses only kernel reduction.
-/

namespace Collatz.Cut.Grid

def A (n : ℕ) : ℕ :=
  (1630044453308606026402296898308448119638061032757840699472467588196916929279746242932048420606800155696210494092372398297111889417 >>> (3*(n%144))) % 8

def B (n : ℕ) : ℕ :=
  (1602991974495913962017974860665907853258783479901608455763569407873518977710656421996783523173174991240265606367047128431880045640 >>> (3*(n%144))) % 8

def Open (n : ℕ) : Prop :=
  n%18 = 3 ∨ n%18 = 15

def Free (n : ℕ) : Prop :=
  Open n ∧ n%72 ≠ 15 ∧ n%48 ≠ 9

instance (n : ℕ) : Decidable (Free n) := by unfold Free Open; infer_instance

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem lookup : ∀ j : Fin 864,
    (if Free (j.val/6) then 6 else 0) + A (j.val/3) + B (j.val/2) ≤
      1 + A (j.val/6) + B (j.val/6) := by
  decide +kernel

private theorem table_bounds : ∀ j : Fin 144, A j.val ≤ 4 ∧ B j.val ≤ 3 := by
  decide +kernel

private theorem bounds (n : ℕ) : A n ≤ 4 ∧ B n ≤ 3 := by
  simpa [A,B] using table_bounds ⟨n%144,by omega⟩

private theorem table (m : ℕ) :
    (if Free (m/6) then 6 else 0) + A (m/3) + B (m/2) ≤
      1 + A (m/6) + B (m/6) := by
  have h := lookup ⟨m%864,by omega⟩
  have e : Free (m%864/6) ↔ Free (m/6) := by unfold Free Open; omega
  rw [if_congr e rfl rfl] at h
  unfold A B at *
  rwa [show (m%864/6)%144=(m/6)%144 by omega,
    show (m%864/3)%144=(m/3)%144 by omega,
    show (m%864/2)%144=(m/2)%144 by omega] at h

def token (r i q : ℕ) : ℕ := (r*3^(q+1)-1)/2^i

def screen (r i q : ℕ) : ℕ := if Free (token r i q) then 1 else 0

theorem cell (r i q : ℕ) :
    6 * screen r (i+1) q + A (token r i q) + B (token r (i+1) (q+1)) ≤
    1 + A (token r (i+1) q) + B (token r (i+1) q) := by
  let z := r*3^(q+1)
  let m := (6*z-1)/2^(i+1)
  have six : m/6 = token r (i+1) q := by
    dsimp only [m,token]
    rw [Nat.div_div_eq_div_mul, mul_comm _ 6, ← Nat.div_div_eq_div_mul,
      show (6*z-1)/6=z-1 by omega]
  have three : m/3 = token r i q := by
    dsimp only [m,token]
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_assoc, mul_comm (2^i),
      ← Nat.div_div_eq_div_mul, show (6*z-1)/(2*3)=z-1 by omega]
  have two : m/2 = token r (i+1) (q+1) := by
    dsimp only [m,token]
    rw [Nat.div_div_eq_div_mul, mul_comm _ 2, ← Nat.div_div_eq_div_mul,
      pow_succ 3 (q+1), ← mul_assoc r, show (6*z-1)/2=z*3-1 by omega]
  have h := table m
  rw [six, three, two] at h
  unfold screen
  split <;> split at h <;> omega

open Finset Function

variable {k i q u r : ℕ} {p : ℕ × ℕ}

private theorem mark (h : Crossing k 1 r p i q u) : token r i q = 2*u-1 := by
  have hu := h.residue
  obtain ⟨hl,hh⟩ := h.window
  rw [one_mul] at hl hh
  have eq : (2*u-1)*2^i + 2^i = 2^i*(2*u) := by
    rw [← Nat.succ_mul, show (2*u-1).succ = 2*u by omega, mul_comm]
  have hp := Nat.two_pow_pos i
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

private theorem finish {b v t : ℕ} (h : Crossing k 1 r p i q u)
    (hb : i+b < k) (hv : shortcut^[b] u = v) (ht : oddInputs b u = t) :
    p = (shortcut^[k-(i+b+1)] v, (q+t)+1 + oddInputs (k-(i+b+1)) v) := by
  rw [h.final,show k-(i+1) = b + (k-(i+b+1)) by omega, oddInputs_add_steps,
    Nat.add_comm b (k-(i+b+1)),iterate_add_apply,hv,ht]
  congr 1
  omega


/-- Two even steps return to a valid cell without changing the label. -/
private theorem jump_two (h : Crossing k 1 r p i q u) (hb : i+2 < k)
    (hu : u%36 = 8) : Crossing k 1 r p (i+2) q (u/4) := by
  have h₁ : u%2 = 0 := by omega
  have h₂ : u/2%2 = 0 := by omega
  have hv : shortcut^[2] u = u/4 := by
    simp [iterate_succ_apply,shortcut,h₁,h₂]
    omega
  have ht : oddInputs 2 u = 0 := by simp [oddInputs,shortcut,h₁,h₂]
  have hm : 1 * 2^(i+2+1) * (u/4) = 1 * 2^(i+1)*u := by
    rw [show i+2+1 = i+1+2 by omega,pow_add, one_mul, one_mul, mul_assoc,
      show 2^2*(u/4)=u by omega]
  refine ⟨by omega, fun _ => by omega, hm.symm ▸ h.lower, ?_, finish h hb hv ht⟩
  rw [hm, pow_add 2 i 2, one_mul]
  have := h.upper
  rw [one_mul] at this
  omega

/-- One odd and two even steps contract the error into a new cell. -/
private theorem jump_three (h : Crossing k 1 r p i q u) (hb : i+3 < k)
    (hu : u%24 = 5) : Crossing k 1 r p (i+3) (q+1) ((3*u+1)/8) := by
  have h₁ : u%2 = 1 := by omega
  have h₂ : (3*u+1)/2%2 = 0 := by omega
  have h₃ : (3*u+1)/2/2%2 = 0 := by omega
  have hv : shortcut^[3] u = (3*u+1)/8 := by
    simp [iterate_succ_apply,shortcut,h₁,h₂,h₃]
    omega
  have ht : oddInputs 3 u = 1 := by simp [oddInputs,shortcut,h₁,h₂,h₃]
  have hm : 1 * 2^(i+3+1) * ((3*u+1)/8) = 3*(1 * 2^(i+1)*u)+2*2^i := by
    rw [show i+3+1 = i+1+3 by omega,pow_add, one_mul, mul_assoc,
      show 2^3*((3*u+1)/8)=3*u+1 by omega,pow_succ]
    ring
  refine ⟨by omega, fun _ => by omega, ?_, ?_, finish h hb hv ht⟩
  · rw [hm,pow_succ 3 (q+1), ← mul_assoc r]
    have := h.lower
    omega
  rw [hm,pow_succ 3 (q+1), ← mul_assoc r,pow_add 2 i 3, one_mul]
  have := h.upper
  rw [one_mul] at this
  omega


/-- Only q = 0 and the last three rows are charged without the screen. -/
def fee (k r i q : ℕ) : ℕ :=
  screen r i q + (if q = 0 then 1 else 0) + (if k < i+4 then 1 else 0)

private theorem normalize {i q u : ℕ} (h : Crossing k 1 r p i q u) (hi : i < k) (hq : q < i) :
    ∃ j w v, j < k ∧ w < j ∧ Crossing k 1 r p j w v ∧ 0 < fee k r j w := by
  by_cases small : q = 0 ∨ k < i+4
  · refine ⟨i,q,u,hi,hq,h,?_⟩
    unfold fee
    split_ifs <;> omega
  by_cases h₁ : u%36 = 8
  · exact normalize (jump_two h (by omega) h₁) (by omega) (by omega)
  by_cases h₂ : u%24 = 5
  · exact normalize (jump_three h (by omega) h₂) (by omega) (by omega)
  have hs : Free (token r i q) := by
    rw [mark h]
    have := h.residue
    have := h.higher (by omega)
    unfold Free Open
    omega
  refine ⟨i,q,u,hi,hq,h,?_⟩
  unfold fee screen
  rw [ite_eq_left hs]
  omega
termination_by k-i
decreasing_by all_goals omega

open scoped Classical

private noncomputable def atCell (k r i q : ℕ) : Finset (ℕ × ℕ) :=
  (shared k r).filter (fun p => ∃ u, Crossing k 1 r p i q u ∧ 0 < fee k r i q)

private theorem card_cell (k r i q : ℕ) : (atCell k r i q).card ≤ fee k r i q := by
  by_cases hp : 0 < fee k r i q
  · apply le_trans _ hp
    apply card_le_one.mpr
    intro p h p' h'
    obtain ⟨u,hu,_⟩ := (mem_filter.mp h).2
    obtain ⟨v,hv,_⟩ := (mem_filter.mp h').2
    exact hu.unique hv
  simp [atCell,hp]

theorem card_fee (k r : ℕ) :
    (shared k r).card ≤ ∑ i ∈ range k, ∑ q ∈ range i, fee k r i q := by
  let U := fun i => (range i).biUnion (atCell k r i)
  have sub : shared k r ⊆ (range k).biUnion U := by
    intro p hp
    obtain ⟨i,q,u,hi,hq,h⟩ := share_crossing hp
    obtain ⟨j,w,v,hj,hw,hv,hf⟩ := normalize h hi hq
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr
      ⟨w,mem_range.mpr hw,mem_filter.mpr ⟨hp,v,hv,hf⟩⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  exact sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun q _ => card_cell k r i q)


/-- The vertical potential pays at most three per row. -/
private theorem row (r i : ℕ) :
    6 * (∑ q ∈ range (i+1), screen r (i+1) q) +
        (∑ q ∈ range i, A (token r i q)) ≤
    i+1 + 3 + (∑ q ∈ range (i+1), A (token r (i+1) q)) := by
  have h := sum_le_sum (s := range (i+1)) (fun q _ => cell r i q)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, mul_one] at h
  rw [sum_range_succ (fun q => A (token r i q)),
    sum_range_succ' (fun q => B (token r (i+1) q)),
    sum_range_succ (fun q => B (token r (i+1) (q+1)))] at h
  have := (bounds (token r (i+1) 0)).2
  omega

private theorem triangle (r t : ℕ) :
    12 * (∑ i ∈ range (t+1), ∑ q ∈ range i, screen r i q) ≤
      t*(t+1) + 6*t + 2*(∑ q ∈ range t, A (token r t q)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ _ (t+1)]
    have hr := row r t
    rw [show (t+1)*(t+1+1)=t*(t+1)+2*(t+1) by ring]
    omega

theorem screen_total (k r : ℕ) :
    12 * (∑ i ∈ range k, ∑ q ∈ range i, screen r i q) ≤ k*(k+13) := by
  cases k with
  | zero => simp
  | succ t =>
    have hb := sum_le_sum (s := range t) fun q _ => (bounds (token r t q)).1
    simp only [sum_const, card_range, smul_eq_mul] at hb
    have := triangle r t
    rw [show (t+1)*(t+1+13)=t*(t+1)+14*t+14 by ring]
    omega


private theorem q_zero (k : ℕ) :
    (∑ i ∈ range k, ∑ q ∈ range i, if q = 0 then 1 else (0:ℕ)) ≤ k := by
  have h (i : ℕ) : (∑ q ∈ range i, if q = 0 then 1 else (0:ℕ)) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> omega
  simpa using sum_le_sum (s := range k) fun i _ => h i

private theorem last_three (k : ℕ) :
    (∑ i ∈ range k, ∑ _q ∈ range i, if k < i+4 then 1 else (0:ℕ)) ≤ 3*k := by
  have hset : ((range k).filter fun i => k < i+4) = Ico (k-3) k := by
    ext i
    rw [mem_filter, mem_range, mem_Ico]
    omega
  simp only [sum_const,card_range,smul_eq_mul,mul_ite,mul_one,mul_zero, ← sum_filter, hset]
  have h := sum_le_sum (s := Ico (k-3) k) fun i hi => (mem_Ico.mp hi).2.le
  rw [sum_const,Nat.card_Ico,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right k (by omega))

end Collatz.Cut.Grid

namespace Collatz.Cut

open Finset

theorem shared_twelfth (k r : ℕ) : (shared k r).card ≤ k*(k+61)/12 := by
  have h := Grid.card_fee k r
  simp only [Grid.fee,sum_add_distrib] at h
  have := Grid.q_zero k
  have := Grid.last_three k
  have := Grid.screen_total k r
  rw [show k*(k+61)=k*(k+13)+48*k by ring]
  omega

/-- The bound is simultaneous for every choice of retained odd counts. -/
theorem translated_twelfth (k r : ℕ) (J : ℕ → Prop) [DecidablePred J] :
    ((Trace.jointImage k r k).filter (fun p => J p.2)).card ≤
      ((Trace.jointImage k 0 k).filter (fun p => J p.2)).card + k*(k+61)/12 := by
  rw [translated_card_mod]
  exact Nat.add_le_add_left ((card_filter_le _ _).trans (shared_twelfth _ _)) _

theorem joint_image_twelfth (k r : ℕ) :
    (Trace.jointImage k r k).card ≤ (Trace.jointImage k 0 k).card + k*(k+61)/12 := by
  simpa only [filter_true] using translated_twelfth k r (fun _ => True)

end Collatz.Cut
