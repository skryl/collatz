import Collatz.PrefixMoments
import Collatz.CopyRate

/-!
# Counting atypical low digits

Test 16v² low bits and allow a deviation u v from half that length
in the odd count. The translation in endpoint coordinates is less
than u² at typical labels. The discarded fraction is at most 232/u.
-/
namespace Collatz

private theorem count_repeated {P : Nat → Prop} {W C L : Nat}
    (h : ∀ a, W*tally P a L ≤ C*L) (n : Nat) :
    W*tally P 0 (n*L) ≤ C*(n*L) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.succ_mul n,tally_add,Nat.mul_add W,Nat.mul_add C]
    exact Nat.add_le_add ih (h _)

theorem count_tiles {P : Nat → Prop} {W C L : Nat} (hl : 0<L)
    (h : ∀ a, W*tally P a L ≤ C*L) : CountBound P W (2*C) L := by
  intro X hX
  have hi : X≤(X/L+1)*L ∧ (X/L+1)*L≤2*X := by
    rw [Nat.succ_mul (X/L),Nat.mul_comm (X/L)]
    have := Nat.mod_add_div X L
    have := Nat.mod_lt X hl
    omega
  rw [Nat.mul_comm 2 C,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left W (tally_mono P 0 hi.1))
    (Nat.le_trans (count_repeated h _) (Nat.mul_le_mul_left C hi.2))

def Atypical (u v n : Nat) : Prop :=
  u*v ≤ imbalance (16*(v*v)) n ∨ u ≤ remainderRoot (16*(v*v)) n

theorem atypical_tiles {u v : Nat} (hu : 0<u) (hv : 0<v) (a : Nat) :
    u*tally (Atypical u v) a (2^(16*(v*v))) ≤ 116*2^(16*(v*v)) := by
  let t := 16*(v*v)
  let B := fun n => u*v≤imbalance t n
  let R := fun n => u≤remainderRoot t n
  have hi (n : Nat) (h : B n) : (u*v)^2 ≤ imbalance t n ^ 2 :=
    Nat.pow_le_pow_left h _
  have hb := Nat.le_trans (windowSum_markov hi a (2^t)) (imbalance_bound t a)
  have hr := Nat.le_trans
    (windowSum_markov (P := R) (a := u) (f := remainderRoot t) (fun _ h => h) a (2^t))
    (remainder_bound t a)
  have h₁ : u*tally B a (2^t) ≤ 16*2^t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hv hv)
    calc
      _ = (u*(v*v))*tally B a (2^t) := by ac_rfl
      _ ≤ (u*v)^2*tally B a (2^t) := by
        apply Nat.mul_le_mul_right
        rw [Nat.mul_pow,Nat.pow_two v]
        exact Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left u hu)
      _ ≤ t*2^t := hb
      _ = _ := by unfold t; ac_rfl
  have ht := Nat.mul_le_mul_left u
    (tally_either (P := Atypical u v) (Q := B) (R := R) (fun _ e => e) a (2^t))
  rw [Nat.mul_add] at ht
  change u*tally (Atypical u v) a (2^t) ≤ 116*2^t
  omega

theorem atypical_bound {u v : Nat} (hu : 0<u) (hv : 0<v) :
    CountBound (Atypical u v) u 232 (2^(16*(v*v))) :=
  count_tiles (Nat.two_pow_pos _) (atypical_tiles hu hv)

theorem typical_count {u v n : Nat} (h : ¬ Atypical u v n) :
    8*(v*v)-u*v ≤ digitCount (16*(v*v)) n ∧ digitCount (16*(v*v)) n ≤ 8*(v*v)+u*v := by
  unfold Atypical imbalance at h
  omega

theorem typical_shift {u v n : Nat} (h : ¬ Atypical u v n) :
    digitShift (16*(v*v)) n < u*u*2^(16*(v*v)) := by
  have he : remainderRoot (16*(v*v)) n < u := Nat.lt_of_not_ge (fun e => h (.inr e))
  unfold remainderRoot at he
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt _) (Nat.mul_le_mul he he)

theorem Invariant.steps_all {P : Nat → Prop} (h : Invariant P) (t n : Nat) :
    P (steps t n) ↔ P n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [steps]
    by_cases hz : steps t n=0
    · rw [hz] at ih ⊢; exact ih
    · exact (h _ (by omega)).symm.trans ih

theorem switches_bound :
    ∃ C : Nat, ∀ S : Nat → Prop, Invariant S → ∀ u : Nat, 0<u →
      CountBound (Changes S) u C (2^(u*u)) := by
  obtain ⟨C,hC⟩ := pair_square
  refine ⟨2*(C+1),fun S h u hu => count_tiles (Nat.two_pow_pos _) (fun a => ?_)⟩
  rw [Nat.mul_comm (C+1)]
  apply Nat.le_trans _ (hC u hu 1 a)
  apply Nat.mul_le_mul_left
  apply tally_subset
  intro n hn e
  apply hn
  rw [← h.steps_all (2*(u*u)) n,← h.steps_all (2*(u*u)) (n+1),e]

end Collatz
