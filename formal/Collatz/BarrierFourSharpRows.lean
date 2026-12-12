import Collatz.BarrierFourSharpTable

namespace Collatz.Barrier.Four.Sharp

private theorem specialize {n : ℕ} {f : ℤ → Bool} (h : all n f = true)
    {i : ℤ} (hi : 0 ≤ i) (hl : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show all (n+1) f = (all n f && f n) from rfl, Bool.and_eq_true] at h
    rcases eq_or_ne i (n:ℤ) with e | e
    · simpa only [e] using h.2
    · exact ih h.1 (by omega)

private theorem check_mod (A B C D j : ℤ) (hA : A%2=1) (hB : B%2=1)
    (hC : C%2=1) (hD : D%2=1) : checkRow (A%8) (B%8) (C%8) (D%8) (j%8) = true := by
  have h := checked
  unfold trials at h
  have h₁ := specialize h (i := A%8/2) (by omega) (by omega)
  have h₂ := specialize h₁ (i := B%8/2) (by omega) (by omega)
  have h₃ := specialize h₂ (i := C%8/2) (by omega) (by omega)
  have h₄ := specialize h₃ (i := D%8/2) (by omega) (by omega)
  have h₅ := specialize h₄ (i := j%8) (by omega) (by omega)
  rwa [show 2*(A%8/2)+1=A%8 by omega, show 2*(B%8/2)+1=B%8 by omega,
    show 2*(C%8/2)+1=C%8 by omega, show 2*(D%8/2)+1=D%8 by omega] at h₅


private theorem value_congr {A B C D j E F G H k : ℤ} (hA : A%8=E%8) (hB : B%8=F%8)
    (hC : C%8=G%8) (hD : D%8=H%8) (hj : j%4=k%4) :
    value A B C D j = value E F G H k := by
  unfold value lane
  rw [hA, hB, hC, hD, hj]

private theorem mod_eq (x y : ℤ) : x%y ≡ x [ZMOD y] := Int.emod_emod x y

private theorem congr_cf (A : ℤ) (e : ℕ) : cf (A%8) e%8 = cf A e%8 :=
  Int.ModEq.mul_left _ (mod_eq A 8)

private theorem bit_mod (A B C D j : ℤ) (e f g h : ℕ) :
    chargeBit (A%8) (B%8) (C%8) (D%8) (j%8) e f g h = chargeBit A B C D j e f g h := by
  have h₁ : shift (A%8) (B%8) (C%8) (D%8) (j%8) e f g h%8 =
      shift A B C D j e f g h%8 :=
    ((mod_eq j 8).mul_left 3).add (((((mod_eq A 8).mul_right (e:ℤ)).add
      ((mod_eq B 8).mul_right f)).add ((mod_eq C 8).mul_right g)).add
        ((mod_eq D 8).mul_right h))
  have hj : (j%8)%2=j%2 := by omega
  unfold chargeBit
  rw [hj]
  congr 2
  apply value_congr (congr_cf A e) (congr_cf B f) (congr_cf C g) (congr_cf D h)
  omega


theorem row_bound (A B C D j : ℤ) (hA : A%2=1) (hB : B%2=1)
    (hC : C%2=1) (hD : D%2=1) :
    50000 ≤ value A B C D j ∧
    10000 * chargeRow A B C D j ≤ 5005 * (top+bot)^4 * value A B C D j := by
  have h := check_mod A B C D j hA hB hC hD
  have hv : value (A%8) (B%8) (C%8) (D%8) (j%8) = value A B C D j :=
    value_congr (mod_eq A 8) (mod_eq B 8) (mod_eq C 8) (mod_eq D 8) (by omega)
  have hr : chargeRow (A%8) (B%8) (C%8) (D%8) (j%8) = chargeRow A B C D j := by
    unfold chargeRow
    simp only [bit_mod]
  simpa only [checkRow, hr, hv, Bool.and_eq_true, decide_eq_true_eq] using h

theorem value_upper (A B C D j : ℤ) : value A B C D j ≤ 100000 :=
  (Nat.mod_lt _ (by decide : 0 < 65536)).le.trans (by decide)

end Collatz.Barrier.Four.Sharp
