import Collatz.Word

/-!
The ballot lower bound starts with a cyclic rotation at a minimum of
the prefix slope. All rational comparisons are cross-multiplied here.
-/
namespace Collatz

theorem ones_add (w a b : Nat) :
    ones w (a+b) = ones w a + ones (w/2^a) b := by
  induction b with
  | zero => simp [ones]
  | succ b ih =>
    rw [Nat.add_succ, ones, ih, ones, Nat.add_assoc]
    simp only [bit, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem ones_low (w k : Nat) {i : Nat} (hi : i ≤ k) :
    ones (w%2^k) i = ones w i := by
  have h := code_prefix (code_decode w k) hi
  have e : code (decode w k) i = w%2^k%2^i := by
    rw [Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 hi), h]
  exact (word_data e).1.trans (word_data h).1.symm

theorem ones_lift {r k : Nat} (hr : r < 2^k) (q : Nat) {i : Nat} (hi : i ≤ k) :
    ones (r+2^k*q) i = ones r i := by
  rw [← ones_low (r+2^k*q) k hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem ones_append {r a : Nat} (hr : r < 2^a) (q b : Nat) :
    ones (r+2^a*q) (a+b) = ones r a + ones q b := by
  rw [ones_add, ones_lift hr _ (Nat.le_refl a),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.zero_add]

def rotate (w k a : Nat) := w/2^a + 2^(k-a)*(w%2^a)

theorem quotient_lt {w k a : Nat} (hw : w < 2^k) (ha : a ≤ k) :
    w/2^a < 2^(k-a) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel ha]
  exact hw

theorem rotate_lt {w k a : Nat} (hw : w < 2^k) (ha : a ≤ k) :
    rotate w k a < 2^k := by
  have g := quotient_lt hw ha
  have r := Nat.mod_lt w (Nat.two_pow_pos a)
  have e := Nat.mul_le_mul_left (2^(k-a)) r
  rw [Nat.mul_succ, ← Nat.pow_add, Nat.sub_add_cancel ha] at e
  unfold rotate
  omega

theorem rotate_inverse {w k a : Nat} (hw : w < 2^k) (ha : a ≤ k) :
    rotate (rotate w k a) k (k-a) = w := by
  have l := quotient_lt hw ha
  unfold rotate
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.sub_sub_self ha, Nat.mod_add_div]

theorem rotate_distinct {k a : Nat} (ha : a ≤ k) :
    DistinctOn (fun w => rotate w k a) (2^k) := by
  intro i hi j hj h
  change rotate i k a = rotate j k a at h
  rw [← rotate_inverse hi ha, ← rotate_inverse hj ha, h]

theorem rotate_count {w k a : Nat} (hw : w < 2^k) (ha : a ≤ k) :
    ones (rotate w k a) k = ones w k := by
  have e := ones_append (quotient_lt hw ha) (w%2^a) a
  rw [Nat.sub_add_cancel ha, ones_low w a (Nat.le_refl _)] at e
  have f := ones_add w a (k-a)
  rw [Nat.add_sub_of_le ha] at f
  exact e.trans ((Nat.add_comm _ _).trans f.symm)

theorem choose_min (f : Nat → Nat) (k : Nat) :
    ∃ a ≤ k, ∀ i ≤ k, f a ≤ f i := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl _, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih
    by_cases g : f a ≤ f (k+1)
    · refine ⟨a,by omega,?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact g
      · exact he _ (by omega)
    · refine ⟨k+1,Nat.le_refl _,?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_not_ge g) (he _ (by omega))

def scaledSlope (w k i : Nat) := 3^(ones w i) * 2^(k-i)

theorem min_ratio {w k a j : Nat} (ha : a ≤ k) (hj : j ≤ k)
    (he : scaledSlope w k a ≤ scaledSlope w k j) :
    3^(ones w a)*2^j ≤ 3^(ones w j)*2^a := by
  have g := Nat.mul_le_mul_right (2^a*2^j) he
  unfold scaledSlope at g
  rw [← Nat.mul_assoc, Nat.mul_assoc (3^_) (2^(k-a)), ← Nat.pow_add, Nat.sub_add_cancel ha,
    Nat.mul_comm (2^a) (2^j), ← Nat.mul_assoc, Nat.mul_assoc (3^_) (2^(k-j)),
    ← Nat.pow_add, Nat.sub_add_cancel hj,
    Nat.mul_right_comm (3^_) (2^k), Nat.mul_right_comm (3^(ones w j)) (2^k)] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.two_pow_pos _)

theorem safe_rotation {w k a : Nat} (hw : w < 2^k) (ha : a ≤ k)
    (h : 2^k ≤ 3^(ones w k))
    (least : ∀ i ≤ k, scaledSlope w k a ≤ scaledSlope w k i) :
    SafeWord (rotate w k a) k := by
  intro j hj
  have l := quotient_lt hw ha
  by_cases e : j ≤ k-a
  · have p := min_ratio ha (by omega : a+j ≤ k) (least (a+j) (by omega))
    rw [ones_add, Nat.pow_add, Nat.pow_add] at p
    rw [rotate, ones_lift l _ e]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 3) (n := ones w a) (by decide))
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
    rw [Nat.mul_assoc, Nat.mul_comm (2^j)]
    exact p
  · let b := j-(k-a)
    have hb : b ≤ a := by unfold b; omega
    have p := min_ratio ha (Nat.le_trans hb ha) (least b (by omega))
    have u := Nat.mul_le_mul h p
    have t := ones_add w a (k-a)
    rw [Nat.add_sub_of_le ha] at t
    rw [t, Nat.pow_add] at u
    have o := ones_append l (w%2^a) b
    rw [show k-a+b=j by unfold b; omega, ones_low w a hb] at o
    rw [rotate, o, Nat.pow_add]
    let c := 3^(ones w a) * 2^a
    apply Nat.le_of_mul_le_mul_left _
      (show 0 < c from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos a))
    calc
      c*2^j = 2^k*(3^(ones w a)*2^b) := by
        unfold c
        rw [Nat.mul_assoc, ← Nat.pow_add, show a+j=k+b by unfold b; omega, Nat.pow_add]
        ac_rfl
      _ ≤ _ := u
      _ = _ := by unfold c; ac_rfl

theorem ballot_rotation {w k : Nat} (hk : 0 < k) (hw : w < 2^k)
    (h : 2^k ≤ 3^(ones w k)) :
    ∃ a < k, SafeWord (rotate w k a) k := by
  obtain ⟨a,ha,least⟩ := choose_min (scaledSlope w k) k
  rcases Nat.eq_or_lt_of_le ha with rfl|lt
  · have l : scaledSlope w a 0 ≤ scaledSlope w a a := by simpa [scaledSlope, ones] using h
    exact ⟨0,hk,safe_rotation hw (Nat.zero_le _) h fun i hi => Nat.le_trans l (least i hi)⟩
  · exact ⟨a,lt,safe_rotation hw ha h least⟩

end Collatz
