import Collatz.Stretch

/-!
# A common integer grid for comparing two prefix colorings

The i-th site in a common subdivision corresponds to labels
i/Y and i/X, rounded down. When X = floor(Y B/A) the latter is
at most two integer positions to the right of floor(A (i/Y)/B).
-/
namespace Collatz

theorem div_bounds {i k : Nat} (hk : 0<k) : i/k*k≤i ∧ i<(i/k+1)*k := by
  rw [Nat.succ_mul (i/k),Nat.mul_comm (i/k)]
  have := Nat.mod_add_div i k
  have := Nat.mod_lt i hk
  omega

private theorem align_low {n m X Y A B : Nat}
    (hb : 0<B) (h : n*Y<(m+1)*X) (ha : X*A≤Y*B) : A*n/B≤m := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hb]
  apply Nat.lt_of_mul_lt_mul_right (a := X)
  calc
    _ = n*(X*A) := by ac_rfl
    _ ≤ n*(Y*B) := Nat.mul_le_mul_left _ ha
    _ = n*Y*B := by ac_rfl
    _ < (m+1)*X*B := Nat.mul_lt_mul_of_pos_right h hb
    _ = _ := by ac_rfl

private theorem align_high {n m X Y A B : Nat} (hb : 0<B)
    (hn : n<X) (h : m*X<(n+1)*Y) (hab : A≤B) (ha : Y*B<(X+1)*A) : m≤A*n/B+2 := by
  have he : A*n<(A*n/B+1)*B := (div_bounds hb).2
  have ht : m*(X*B)<(A*n/B+1)*(X*B)+X*B+X*B := by
    calc
      _ = m*X*B := by ac_rfl
      _ < (n+1)*Y*B := Nat.mul_lt_mul_of_pos_right h hb
      _ = (n+1)*(Y*B) := by ac_rfl
      _ ≤ (n+1)*((X+1)*A) := Nat.mul_le_mul_left _ (Nat.le_of_lt ha)
      _ = A*n*X + X*A + (n+1)*A := by grind
      _ ≤ ((A*n/B+1)*B)*X+X*B+X*B :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right X (Nat.le_of_lt he))
          (Nat.mul_le_mul_left _ hab)) (Nat.mul_le_mul hn hab)
      _ = _ := by ac_rfl
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := X*B)
  rw [show (A*n/B+2).succ*(X*B)=(A*n/B+1)*(X*B)+X*B+X*B by grind]
  exact ht

theorem align_grid {X Y A B i : Nat} (hA : 0<A) (hab : A≤B) (hy : 0<Y)
    (hX : X=Y*B/A) (hi : i<X*Y) :
    A*(i/Y)/B≤i/X ∧ i/X≤A*(i/Y)/B+2 := by
  have hx : 0<X := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hb : 0<B := by omega
  have ha : X*A≤Y*B ∧ Y*B<(X+1)*A := by rw [hX]; exact div_bounds hA
  have h₁ := div_bounds (i := i) hx
  have h₂ := div_bounds (i := i) hy
  exact ⟨align_low hb (by omega) ha.1,align_high hb ((Nat.div_lt_iff_lt_mul hy).mpr hi)
    (by omega) hab ha.2⟩

/-- Number of sites in the common refinement where the first
coloring holds and the second fails. -/
noncomputable def loss (P : Nat → Prop) (N X : Nat) :=
  tally (fun i => P (i/X) ∧ ¬ P (i/N)) 0 (N*X)

theorem loss_self (P : Nat → Prop) (N : Nat) : loss P N N=0 :=
  tally_zero (fun _ _ h => h.2 h.1)

theorem loss_compare {P Bad : Nat → Prop} {N X Y : Nat} (hn : 0<N)
    (hc : ∀ i, i<X*Y → ¬ Bad (i/Y) → P (i/X) → P (i/Y)) :
    loss P N X * Y ≤ loss P N Y * X + tally Bad 0 X * (N*Y) := by
  unfold loss
  rw [← tally_stretch,← tally_stretch,← tally_stretch,Nat.mul_right_comm N Y X,
    show X*(N*Y)=N*X*Y by ac_rfl]
  let F := fun i => P (i/Y/X) ∧ ¬ P (i/Y/N)
  let G := fun i => P (i/X/Y) ∧ ¬ P (i/X/N)
  let H := fun i => Bad (i/(N*Y))
  apply Nat.le_trans _ (tally_either (P := fun i => G i ∨ H i)
    (Q := G) (R := H) (fun _ e => e) 0 (N*X*Y))
  apply tally_inside (P := F)
  intro i _ hi h
  have hd : i/N < X*Y := by
    rw [Nat.div_lt_iff_lt_mul hn,Nat.mul_comm _ N,← Nat.mul_assoc]
    simpa using hi
  have h₁ : i/Y/X=i/X/Y := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm Y X]
  have h₂ : i/Y/N=i/N/Y := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm Y N]
  have h₃ : i/X/N=i/N/X := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm X N]
  by_cases he : Bad (i/N/Y)
  · right
    rwa [Nat.div_div_eq_div_mul] at he
  · left
    unfold F at h
    unfold G
    rw [h₁,h₂] at h
    rw [h₃]
    exact ⟨h.1,fun e => h.2 (hc _ hd he e)⟩

end Collatz
