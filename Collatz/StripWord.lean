import Collatz.Exit
import Collatz.Gap

/-!
The lower wall is now the start itself. The critical bit is the smallest
choice that keeps the multiplicative slope at least one. Until the input
runs out a single residue gives all paths between the two walls.
-/
namespace Collatz

def criticalCount : Nat → Nat
  | 0 => 0
  | k+1 => criticalCount k + (if 3^(criticalCount k) < 2^(k+1) then 1 else 0)

def criticalBit (k : Nat) := if 3^(criticalCount k) < 2^(k+1) then 1 else 0

def criticalWord : Nat → Nat
  | 0 => 0
  | k+1 => criticalWord k + 2^k * criticalBit k

def stripResidue (k : Nat) := decode (criticalWord k) k

theorem critical_bit_le (k : Nat) : criticalBit k ≤ 1 := by
  unfold criticalBit
  split <;> omega

theorem critical_word_lt (k : Nat) : criticalWord k < 2^k := by
  induction k with
  | zero => simp [criticalWord]
  | succ k ih =>
    have h := Nat.mul_le_mul_left (2^k) (critical_bit_le k)
    rw [criticalWord,Nat.two_pow_succ]; omega

theorem critical_band (k : Nat) :
    2^k ≤ 3^(criticalCount k) ∧ 3^(criticalCount k) < 3*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := Nat.two_pow_pos k
    rw [criticalCount,Nat.two_pow_succ]
    split
    · rw [Nat.pow_succ]; omega
    · rw [Nat.add_zero]; omega

theorem critical_unique {k s : Nat} (l : 2^k ≤ 3^s) (r : 3^s < 3*2^k) :
    s = criticalCount k := by
  obtain ⟨a,b⟩ := critical_band k
  rcases Nat.lt_trichotomy s (criticalCount k) with lt|eq|gt
  · have t := Nat.pow_le_pow_right (by decide : 0 < 3) (show s+1 ≤ _ from lt)
    rw [Nat.pow_succ] at t
    omega
  · exact eq
  · have t := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show criticalCount k + 1 ≤ s from gt)
    rw [Nat.pow_succ] at t
    omega

theorem critical_code_iff (n k : Nat) :
    code n k = criticalWord k ↔ ∀ j ≤ k, odds n j = criticalCount j := by
  induction k with
  | zero => simp [code,criticalWord,odds,criticalCount]
  | succ k ih =>
    have r : criticalCount (k+1) = criticalCount k + criticalBit k := rfl
    constructor
    · intro e
      have h : code n k = criticalWord k := by
        rw [← code_mod, e, criticalWord, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (critical_word_lt _)]
      have u := ih.mp h
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · rw [code, criticalWord, h] at e
        have last := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e)
        rw [odds, u k (by omega), r, last]
      · exact u _ (by omega)
    · intro e
      have z := e (k+1) (by omega)
      rw [odds, r, e k (by omega)] at z
      rw [code, criticalWord, Nat.add_left_cancel z, ih.mpr (fun j hj => e j (by omega))]

theorem critical_residue_iff (n k : Nat) :
    n % 2^k = stripResidue k ↔ ∀ j ≤ k, odds n j = criticalCount j := by
  rw [← critical_code_iff, stripResidue,
    ← Nat.mod_eq_of_lt (decode_lt (criticalWord k) k)]
  rw [← code_eq_iff, code_decode, Nat.mod_eq_of_lt (critical_word_lt _)]

/-- A start above the cut that has not descended has no slope deficit. -/
theorem safe_above_cut {n k : Nat} (hg : Gap k) (hn : 2^k ≤ n) (alive : Alive n k) :
    Safe n k := by
  have q : 0 < n/2^k := (Nat.div_pos hn (Nat.two_pow_pos _))
  have e := positive_column hg (n%2^k) q
  rw [column, Nat.mod_add_div, weight_one] at e
  have f := (safe_lift (n%2^k) k (n/2^k)).mpr (e.mp alive)
  rwa [Nat.mod_add_div] at f

theorem strip_mandatory {n k : Nat} (hg : Gap k) (hn : 2^k ≤ n)
    (h : Inside n n k) : n%2^k = stripResidue k := by
  have s := safe_above_cut hg hn (fun j hj => (h j hj).1)
  apply (critical_residue_iff n k).mpr
  intro j hj
  apply critical_unique (s j hj)
  have u := Nat.mul_le_mul_left (2^j) (h j hj).2
  rw [affine, ← Nat.mul_assoc, Nat.mul_comm (2^j) 3] at u
  have l : 3^(odds n j) ≤ 3*2^j :=
    Nat.le_of_mul_le_mul_right (by omega) (Nat.le_trans (Nat.two_pow_pos _) hn)
  cases j with
  | zero => simp [odds]
  | succ j =>
    have z := odd_pow (odds n (j+1))
    rw [Nat.two_pow_succ] at l
    omega

/-- Sufficient separation for both walls, including the +1 corrections. -/
def StripGap (k : Nat) : Prop :=
  ∀ j ≤ k, ∀ s ≤ j, 3^s < 2^j → s ≤ 2^j-3^s

theorem strip_top_margin {n k : Nat} (hg : StripGap k)
    (s : 3^(odds n k) < 3*2^k) : odds n k + 3^(odds n k) ≤ 3*2^k := by
  have t := odds_le n k
  cases h : odds n k with
  | zero => rw [h] at s; omega
  | succ a =>
    rw [h, Nat.pow_succ] at s
    rw [h] at t
    have g := hg k (by omega) a (by omega) (by omega)
    rw [Nat.pow_succ]
    omega

theorem strip_sufficient {n k : Nat} (hg : StripGap k)
    (hn : 2^k ≤ n) (h : n%2^k = stripResidue k) : Inside n n k := by
  have e := (critical_residue_iff n k).mp h
  have f (j : Nat) (hj : j ≤ k) : 2^j ≤ 3^(odds n j) ∧ 3^(odds n j) < 3*2^j := by
    rw [e j hj]
    exact critical_band j
  have safe : Safe n k := fun j hj => (f _ hj).1
  intro j hj
  refine ⟨safe_alive safe j hj,?_⟩
  have a := (f j hj).2
  have b := strip_top_margin (n := n) (k := j)
    (fun t ht => hg _ (Nat.le_trans ht hj)) a
  have g := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hj) hn
  have q := bias_bound (n := n) (k := j) (fun i hi => safe i (by omega))
  have l := Nat.mul_le_mul_left (odds n j) (show 3^(odds n j) ≤ 3*n by omega)
  rw [Nat.mul_left_comm (odds n j) 3] at l
  have r := Nat.mul_le_mul_right n b
  rw [Nat.add_mul] at r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  rw [affine,Nat.mul_left_comm (2^j) 3,← Nat.mul_assoc]
  omega

theorem strip_exact {n k : Nat} (hk : k ≤ 1000000000000000) (hn : 2^k ≤ n) :
    Inside n n k ↔ n%2^k = stripResidue k := by
  have g : StripGap k :=
    fun _ ht _ hs => strong_gap_limit (Nat.le_trans ht hk) hs
  exact ⟨strip_mandatory (gap_limit hk) hn, strip_sufficient g hn⟩

def stripCandidate (k : Nat) := 2^k + stripResidue k

theorem strip_candidate_iff {n k : Nat} (hk : k ≤ 1000000000000000)
    (hn : 2^k ≤ n) (hu : n < 2^(k+1)) :
    Inside n n k ↔ n = stripCandidate k := by
  have l : stripResidue k < 2^k := decode_lt _ _
  rw [strip_exact hk hn, stripCandidate]
  have e := Nat.mod_add_div n (2^k)
  have pos := Nat.two_pow_pos k
  have q : n/2^k = 1 := Nat.div_eq_of_lt_le (by omega)
    (by rw [Nat.mul_comm,← Nat.pow_succ]; exact hu)
  rw [q,Nat.mul_one] at e
  omega

theorem strip_candidate_inside {k : Nat} (hk : k ≤ 1000000000000000) :
    Inside (stripCandidate k) (stripCandidate k) k := by
  have l : stripResidue k < 2^k := decode_lt _ _
  exact (strip_candidate_iff hk (by unfold stripCandidate; omega)
    (by rw [Nat.two_pow_succ]; unfold stripCandidate; omega)).mpr rfl

end Collatz
