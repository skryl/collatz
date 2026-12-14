import Collatz.TripleCount
import Collatz.EdgeTest

/-!
# A summable set of windows with at least three outcomes

Give each label two ordinary steps per binary digit of the
left endpoint. At any fixed window length, having three distinct
labels left at this deadline has a finite harmonic sum.
-/
namespace Collatz

def bitDeadline (n : Nat) := 2*(n.log2+1)
def ThreeEdges (t d e n : Nat) :=
  Apart (face t n) (face t (n+d)) (face t (n+e))

theorem ThreeEdges.labels {t d e n : Nat} (h : ThreeEdges t d e n) : ThreeLabels t d e n :=
  ⟨fun e => h.1 (congrArg edgeIndex e),fun e => h.2.1 (congrArg edgeIndex e),
    fun e => h.2.2 (congrArg edgeIndex e)⟩

theorem three_edges_bound (d e : Nat) :
    ∃ C : Nat, ∀ a k t : Nat, 2*k≤t →
      (k+1)*tally (ThreeEdges t d e) a (2^k) ≤ 2^k*C := by
  obtain ⟨C,hC⟩ := three_labels_bound d e
  exact ⟨C,fun a k t ht => Nat.le_trans
    (Nat.mul_le_mul_left _ (tally_subset (fun _ h => h.labels) _ _)) (hC a k t ht)⟩

theorem HarmonicFinite.either {P Q R : Nat → Prop} (h : HarmonicFinite P)
    (g : HarmonicFinite Q) (he : ∀ n, R n → P n ∨ Q n) : HarmonicFinite R := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := g
  refine ⟨C+D,fun k => ?_⟩
  rw [Nat.add_mul]
  apply Nat.le_trans _ (Nat.add_le_add (hC k) (hD k))
  clear hC hD
  induction k with
  | zero => simp [dyadicCost]
  | succ k ih =>
    rw [dyadicCost,dyadicCost,dyadicCost]
    have := tally_either he (2^(k+1)*0) (2^(k+1)*1)
    omega

theorem harmonic_bounded_exists {P : Nat → Nat → Prop} (h : ∀ i, HarmonicFinite (P i)) (w : Nat) :
    HarmonicFinite (fun n => ∃ i, i≤w ∧ P i n) := by
  induction w with
  | zero =>
    apply (h 0).subset
    rintro n ⟨i,hi,he⟩
    rwa [show i=0 by omega] at he
  | succ w ih =>
    apply ih.either (h (w+1))
    rintro n ⟨i,hi,he⟩
    by_cases e : i=w+1
    · right; rwa [e] at he
    · exact .inl ⟨i,by omega,he⟩

private theorem bit_block (d e k : Nat) :
    tally (fun n => ThreeLabels (bitDeadline n) d e n) (2^k) (2^k) ≤
      (startTrio 0 d e).leaves (k+1) := by
  apply Nat.le_trans _ (three_labels_le _ _ _ _ _ (Nat.le_refl _))
  obtain ⟨xs,hn,hl,h⟩ := tally_list (fun n => ThreeLabels (bitDeadline n) d e n) (2^k) (2^k)
  rw [← hl]
  apply list_le_tally hn
  intro n ih
  obtain ⟨hl,hu,he⟩ := h n ih
  have hp := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hl
  have h₁ := (Nat.le_log2 (Nat.ne_of_gt hp)).mpr hl
  have h₂ := (Nat.log2_lt (Nat.ne_of_gt hp)).mpr (by rw [Nat.pow_succ]; omega : n<2^(k+1))
  refine ⟨by omega,by rw [Nat.pow_succ]; omega,?_⟩
  rwa [bitDeadline,show n.log2=k by omega] at he

theorem three_labels_harmonic (d e : Nat) :
    HarmonicFinite (fun n => ThreeLabels (bitDeadline n) d e n) := by
  let P := fun n => ThreeLabels (bitDeadline n) d e n
  let u := startTrio 0 d e
  have bound (k : Nat) : dyadicCost P 0 1 k + tally P 0 (2^k) ≤ 2^k + 2*u.cost k := by
    induction k with
    | zero =>
      rw [dyadicCost,Nat.pow_zero]
      have := tally_le P 0 1
      omega
    | succ k ih =>
      have ht : tally P 0 (2^(k+1)) ≤ tally P 0 (2^k) + u.leaves (k+1) := by
        rw [show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ]; omega,tally_add,Nat.zero_add]
        exact Nat.add_le_add_left (bit_block d e k) _
      rw [dyadicCost,Nat.mul_zero,Nat.mul_one,Trio.cost]
      have he : 2^(k+1)=2^k*2 := Nat.pow_succ _ _
      omega
  obtain ⟨J,hj⟩ := merger_budget
  refine ⟨1+2*u.bound J,fun k => ?_⟩
  change dyadicCost P 0 1 k ≤ _
  have := bound k
  have := Trio.first_merge hj u k
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_comm (u.bound J),Nat.one_mul]
  omega

def Wide (w n : Nat) : Prop :=
  ∃ d, d≤w ∧ ∃ e, e≤w ∧ ThreeLabels (bitDeadline n) d e n

theorem wide_harmonic (w : Nat) : HarmonicFinite (Wide w) :=
  harmonic_bounded_exists (fun d => harmonic_bounded_exists (three_labels_harmonic d) w) w

theorem two_labels {n w : Nat} (h : ¬Wide w n) {d : Nat} (hd : d≤w)
    (he : steps (bitDeadline n) n ≠ steps (bitDeadline n) (n+d)) :
    ∀ e, e≤w → steps (bitDeadline n) (n+e) = steps (bitDeadline n) n ∨
      steps (bitDeadline n) (n+e) = steps (bitDeadline n) (n+d) := by
  intro e he'
  exact Classical.byContradiction fun no => h ⟨d,hd,e,he',he,
    fun g => no (.inr g.symm),fun g => no (.inl g)⟩

def ThreeClocks (d e n : Nat) :=
  ¬SameClock n (n+d) ∧ ¬SameClock (n+d) (n+e) ∧ ¬SameClock (n+e) n

theorem three_clocks_harmonic (d e : Nat) : HarmonicFinite (ThreeClocks d e) :=
  (three_labels_harmonic d e).subset fun _ h =>
    ⟨fun e => h.1 ⟨_,e⟩,fun e => h.2.1 ⟨_,e⟩,fun e => h.2.2 ⟨_,e⟩⟩

def ThreeComponents (d e n : Nat) :=
  0<n ∧ ¬Linked n (n+d) ∧ ¬Linked (n+d) (n+e) ∧ ¬Linked (n+e) n

theorem three_components_harmonic (d e : Nat) : HarmonicFinite (ThreeComponents d e) := by
  apply (three_clocks_harmonic d e).subset
  rintro n ⟨hn,ha,hb,hc⟩
  exact ⟨fun h => ha (h.linked hn (by omega)),fun h => hb (h.linked (by omega) (by omega)),
    fun h => hc (h.linked (by omega) hn)⟩

end Collatz
