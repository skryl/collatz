import Collatz.Word

/-!
Two conditions just on finite words. In the first, divisibility is tested
against a fixed input interval. In the second the boundary heights agree.
Neither condition uses a trajectory function in its statement.
-/
namespace Collatz

def Clear (B k : Nat) : Prop :=
  ∀ w < 2^k, SafeWord w k → ∀ n < B, ¬ 2^k ∣ numeratorAt w k n

def Diagonal : Prop :=
  ∀ k, 0 < k → ∀ w < 2^k, 3^(ones w k) < 2^k →
    (2^k-3^(ones w k)) ∣ offset w k →
      offset w k ≤ 2*(2^k-3^(ones w k))

theorem clear_iff (B k : Nat) : Clear B k ↔ ∀ n < B, ¬ Safe n k := by
  constructor
  · intro h n hn ha
    have e := (Nat.mod_eq_of_lt (code_lt n k)).symm
    exact h _ (code_lt n k) ((safe_word_iff e).mpr ha) n hn ((divides_iff_code _ _ _).mpr e)
  · intro h w _ hs n hn hd
    exact h n hn ((safe_word_iff ((divides_iff_code n w k).mp hd)).mp hs)

theorem clear_iff_residues (B k : Nat) :
    Clear B k ↔ ∀ w < 2^k, SafeWord w k → B ≤ decode w k := by
  constructor
  · intro h w hw hs
    exact Nat.le_of_not_gt fun lt => h w hw hs _ lt
      ((divides_iff_code _ _ _).mpr (code_decode w k))
  · intro h w hw hs n hn hd
    have e := (divides_iff_code _ _ _).mp hd
    have r := (code_eq_iff n (decode w k) k).mp (e.trans (code_decode w k).symm)
    rw [Nat.mod_eq_of_lt (decode_lt w k)] at r
    have := Nat.mod_le n (2^k)
    have := h w hw hs
    omega

theorem clear_later {B k j : Nat} (h : Clear B k) (e : k ≤ j) : Clear B j :=
  (clear_iff B j).mpr fun n hn hs =>
    (clear_iff B k).mp h n hn fun i hi => hs i (Nat.le_trans hi e)

theorem deficit_iff_clear : EveryDeficit ↔ ∀ B, ∃ k, Clear B k := by
  constructor
  · intro h B
    induction B with
    | zero => exact ⟨0, by simp [clear_iff]⟩
    | succ B ih =>
      obtain ⟨k,hk⟩ := ih
      have d : ∃ j, 3^(odds B j) < 2^j := by
        cases B with
        | zero => exact ⟨1, by decide⟩
        | succ => exact h _ (by omega)
      obtain ⟨j,hj⟩ := d
      refine ⟨max j k, (clear_iff _ _).mpr ?_⟩
      intro n hn hs
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|lt
      · exact Nat.not_lt_of_ge (hs j (by omega)) hj
      · exact (clear_iff _ _).mp hk n lt fun i hi => hs i (by omega)
  · intro h n _
    obtain ⟨k,hk⟩ := h (n+1)
    obtain ⟨t,_,hd,_⟩ := first_deficit ((clear_iff _ _).mp hk n (Nat.lt_succ_self _))
    exact ⟨t,hd⟩

theorem word_loop {k w : Nat} (h : 3^(ones w k) < 2^k) (n : Nat) :
    offset w k = (2^k-3^(ones w k))*n ↔
      code n k = w%2^k ∧ orbit n k = n := by
  rw [← word_boundary, numeratorAt, Nat.sub_mul]
  have := Nat.mul_le_mul_right n (Nat.le_of_lt h)
  omega

theorem diagonal_iff : Diagonal ↔ NoHighCycles := by
  constructor
  · intro h n k hn hk he
    let w := code n k
    have hw : code n k = w%2^k := (Nat.mod_eq_of_lt (code_lt n k)).symm
    have hd := cycle_deficit (by omega : 0 < n) hk he
    rw [← (word_data hw).1] at hd
    have eq := (word_loop hd n).mpr ⟨hw,he⟩
    have b := h k hk w (code_lt _ _) hd ⟨n,eq⟩
    rw [eq, Nat.mul_comm 2] at b
    exact Nat.not_le_of_gt hn (Nat.le_of_mul_le_mul_left b (by omega))
  · intro h k hk w _ hd hv
    obtain ⟨n,he⟩ := hv
    have e := ((word_loop hd n).mp he).2
    have lo : n ≤ 2 := Nat.le_of_not_gt fun hn => h _ _ hn hk e
    rw [he, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ lo

theorem conjecture_iff_words : Conjecture ↔ (∀ B, ∃ k, Clear B k) ∧ Diagonal := by
  rw [conjecture_iff_split, deficit_iff_clear, diagonal_iff]

end Collatz
