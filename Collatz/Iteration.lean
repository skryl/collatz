import Collatz.ScaleStep

/-!
# Iterating with a summable error budget

Use J = 32·2^(2p) scale changes before doubling u. The total error
fraction for a batch is at most JD/u. Reserve twice that fraction
before a batch to pay for it and all future batches. This is an
integer induction with no passage to a limit.
-/
namespace Collatz

theorem LossStep.trans {P : Nat → Prop} {N u D F Y Z X : Nat}
    (h : LossStep P N u D Y Z) (g : LossStep P N u F Z X) (hz : 0<Z) :
    LossStep P N u (D+F) Y X := by
  unfold LossStep at *
  apply Nat.le_of_mul_le_mul_right _ hz
  have a := Nat.mul_le_mul_right X h
  have b := Nat.mul_le_mul_right Y g
  grind

theorem CanGrow.batch {P : Nat → Prop} {p D M u N Y : Nat}
    (h : CanGrow P p D M) (hu : M≤u) (hn : 0<N) (hy : 2^(32*u^(2*p))≤Y) (j : Nat) :
    ∃ X, Y*2^(j*u^(2*p))≤X ∧ LossStep P N u (j*D) Y X := by
  induction j with
  | zero => exact ⟨Y,by simp,by simp [LossStep]⟩
  | succ j ih =>
    obtain ⟨Z,hz,hz'⟩ := ih
    have ht := Nat.le_trans hy (Nat.le_trans (Nat.le_mul_of_pos_right Y (Nat.two_pow_pos _)) hz)
    obtain ⟨X,hx,hx'⟩ := h u hu N Z hn ht
    refine ⟨X,?_,?_⟩
    · rw [Nat.succ_mul j,Nat.pow_add,← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hz) hx
    · rw [Nat.succ_mul j]
      exact hz'.trans hx' (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) ht)

def Reserve (P : Nat → Prop) (N u D B Y : Nat) : Prop :=
  B*u*loss P N Y + 2*B*D*N*Y ≤ u*N*Y

theorem Reserve.advance {P : Nat → Prop} {N u D B Y X : Nat}
    (h : Reserve P N u D B Y) (e : LossStep P N u D Y X) (hy : 0<Y) :
    Reserve P N (2*u) D B X := by
  unfold Reserve at *
  unfold LossStep at e
  apply Nat.le_of_mul_le_mul_right _ hy
  have a := Nat.mul_le_mul_right (2*X) h
  have b := Nat.mul_le_mul_left (2*B) e
  grind

theorem Reserve.bound {P : Nat → Prop} {N u D B Y : Nat}
    (h : Reserve P N u D B Y) (hu : 0<u) : B*loss P N Y≤N*Y := by
  unfold Reserve at h
  apply Nat.le_of_mul_le_mul_left _ hu
  rw [Nat.mul_left_comm,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.le_add_right _ _) h

/-- Each batch at least doubles the prefix length and reaches
the initial threshold required by the next value of u. -/
theorem CanGrow.extend {P : Nat → Prop} {p D M N B : Nat}
    (h : CanGrow P p D M) {Y u : Nat} (hn : 0<N) (hu : M≤u) (hu₀ : 0<u)
    (hy : 2^(32*u^(2*p))≤Y)
    (hr : Reserve P N u ((32*2^(2*p))*D) B Y) (k : Nat) :
    ∃ X, k≤X ∧ B*loss P N X≤N*X := by
  have aux (j : Nat) : ∃ X t, j≤X ∧ M≤t ∧ 0<t ∧
      2^(32*t^(2*p))≤X ∧ Reserve P N t ((32*2^(2*p))*D) B X := by
    induction j with
    | zero => exact ⟨Y,u,by omega,hu,hu₀,hy,hr⟩
    | succ j ih =>
      obtain ⟨Z,t,hj,ht,ht₀,hz,hr⟩ := ih
      have hz' := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hz
      obtain ⟨X,hx,hs⟩ := h.batch ht hn hz (32*2^(2*p))
      rw [Nat.mul_assoc 32,← Nat.mul_pow] at hx
      have hl := Nat.le_trans (Nat.le_mul_of_pos_left _ hz') hx
      have hp : 0<32*(2*t)^(2*p) := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      have hb : 1<2^(32*(2*t)^(2*p)) := Nat.lt_of_le_of_lt hp Nat.lt_two_pow_self
      have he := Nat.mul_lt_mul_of_pos_left hb hz'
      exact ⟨X,2*t,by omega,by omega,by omega,hl,hr.advance hs hz'⟩
  obtain ⟨X,t,hx,_,ht,_,hr⟩ := aux k
  exact ⟨X,hx,hr.bound (by omega)⟩

theorem CanGrow.small_loss {P : Nat → Prop} {p D M : Nat}
    (h : CanGrow P p D M) (B : Nat) :
    ∃ L, ∀ N, L≤N → ∀ k, ∃ X, k≤X ∧ B*loss P N X≤N*X := by
  let u := M+2*B*((32*2^(2*p))*D)+1
  refine ⟨2^(32*u^(2*p)),?_⟩
  intro N hn k
  have hN := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  apply h.extend hN (by unfold u; omega : M≤u) (by unfold u; omega) hn _ k
  rw [Reserve,loss_self,Nat.mul_zero,Nat.zero_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold u; omega))

end Collatz
