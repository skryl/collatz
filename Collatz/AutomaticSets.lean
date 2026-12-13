import Collatz.Cylinders

/-!
# The density dichotomy for automatic sets

Uniformly missing one of Q equal subintervals at every depth gives a
(Q-1)^n upper bound at Q^n. Otherwise one finds intervals of length X
within a bounded multiple of X with gaps bounded independently of X.
-/

namespace Collatz

/-- At every scale X there is an interval starting between X and U*X
on which a forward wait of at most D always finds a member. -/
def FrequentIntervals (A : Nat → Prop) : Prop :=
  ∃ D U : Nat, 0 < U ∧ ∀ X, 0 < X → ∃ u, X ≤ u ∧ u ≤ U*X ∧
    ∀ h, h < X → ∃ j, u+h ≤ j ∧ j ≤ u+h+D ∧ A j

private theorem sum_pieces {A : Nat → Prop} {M w : Nat}
    (h : ∀ j, tally A (j*w) w ≤ M) (j p : Nat) :
    tally A (j*w) (p*w) ≤ p*M := by
  induction p with
  | zero => simp [tally]
  | succ p ih =>
    rw [Nat.succ_mul, tally_add, ← Nat.add_mul, Nat.succ_mul p M]
    exact Nat.add_le_add ih (h _)

private theorem lose_piece {A : Nat → Prop} {M w Q : Nat}
    (h : ∀ j, tally A (j*w) w ≤ M) (j i : Nat) (hi : i<Q)
    (hole : tally A ((j*Q+i)*w) w = 0) :
    tally A (j*(Q*w)) (Q*w) ≤ (Q-1)*M := by
  let u := Q-(i+1)
  have he : i+1+u=Q := by unfold u; omega
  have hcut : Q*w=i*w+w+u*w := by rw [← Nat.succ_mul,← Nat.add_mul,he]
  rw [← Nat.mul_assoc, hcut, tally_add, tally_add, ← Nat.add_mul, hole, Nat.add_zero]
  have ha := sum_pieces h (j*Q) i
  have hb := sum_pieces h (j*Q+i+1) u
  rw [show j*Q*w+(i*w+w)=(j*Q+i+1)*w by grind, show Q-1=i+u by omega, Nat.add_mul i u M]
  exact Nat.add_le_add ha hb

/-- A genuine power saving on the number of accepted starts, if the
full-level alternative fails. -/
theorem automatic_power_saving {A : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hn : ¬FullLevels A b) :
    ∃ Q : Nat, 1 < Q ∧ ∀ n j : Nat, tally A (j*Q^n) (Q^n) ≤ (Q-1)^n := by
  obtain ⟨L,hL,H⟩ := automatic_holes hb ha hn
  let Q := b^L
  refine ⟨Q,Nat.one_lt_pow (by omega) hb,?_⟩
  intro n
  induction n with
  | zero => intro j; exact tally_le _ _ 1
  | succ n ih =>
    intro j
    obtain ⟨i,hi,hole⟩ := H (L*n) j
    rw [Nat.pow_succ', Nat.pow_succ' (m := Q-1)]
    apply lose_piece ih j i hi
    apply tally_zero
    intro u hu h
    apply hole
    unfold Extension
    rw [Nat.pow_mul]
    exact ⟨u,hu,h⟩

private theorem no_upper {A : Nat → Prop} {Q : Nat} (hQ : 1<Q)
    (h : ∀ n j : Nat, tally A (j*Q^n) (Q^n) ≤ (Q-1)^n) : ¬ UpperDensity A := by
  rintro ⟨d,hd,H⟩
  let u := Q-1
  have hu : 0 < u := by unfold u; omega
  have huq : u < Q := by unfold u; omega
  let N := d*u*u
  have hp (n : Nat) (hn : N ≤ n) : d*u^(n+1) < Q^n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]
    calc
      _ = d*u*u^N*u^k := by ac_rfl
      _ < Q^N*u^k := Nat.mul_lt_mul_of_pos_right (ratio_power hu huq (d*u)) (Nat.pow_pos hu)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt huq) _)
  obtain ⟨X,hX,hcount⟩ := H (Q^N)
  have hpos : 0 < X := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hX
  have hx : X < Q^X := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hQ _)
  obtain ⟨n,_,hl,hr⟩ := crossing (P := fun i => X < Q^i) (by simp; omega) hx
  have hle : Q^n ≤ X := Nat.le_of_not_gt hl
  have hn : N ≤ n := Nat.le_of_not_gt fun hlt =>
    Nat.not_lt_of_ge hX (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hlt))
  have ht : tally A 0 X ≤ u^(n+1) := Nat.le_trans (tally_mono A 0 (Nat.le_of_lt hr))
    (by simpa only [Nat.zero_mul] using h (n+1) 0)
  exact Nat.not_lt_of_ge (Nat.le_trans hle (Nat.le_trans hcount (Nat.mul_le_mul_left _ ht))) (hp n hn)

/-- Positive upper density forces complete levels at all depths. -/
theorem full_levels_of_upper {A : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) : FullLevels A b := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,hQ,h⟩ := automatic_power_saving hb ha hn
  exact no_upper hQ h hd

private theorem compress_prefix {A : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hf : FullLevels A b) :
    ∃ s K N, ∀ t, N ≤ b^t → ∃ j, j ≤ K ∧
      ∀ i, i < b^t → Extension A b s (j*b^t+i) := by
  obtain ⟨s,H⟩ := hf
  obtain ⟨q,N,state,next,accept,move,out⟩ := ha
  obtain ⟨K,hK⟩ := bounded_states state
  refine ⟨s,K,N,?_⟩
  intro t ht
  obtain ⟨j,hj⟩ := H t
  by_cases hz : j=0
  · exact ⟨j,by omega,hj⟩
  obtain ⟨k,hk,hk',he⟩ := hK j (by omega)
  refine ⟨k,hk',?_⟩
  intro i hi
  obtain ⟨v,hv,hp⟩ := hj i hi
  have large (n : Nat) (hn : 0<n) : N ≤ (n*b^t+i)*b^s+v := by
    have := Nat.le_mul_of_pos_left (b^t) hn
    have := Nat.le_mul_of_pos_right (n*b^t+i) (Nat.pow_pos (by omega : 0<b) (n := s))
    omega
  have same := same_suffix hb move hk (by omega) he t i hi
  have positive (n : Nat) (hn : 0<n) : 0 < n*b^t+i :=
    Nat.add_pos_left (Nat.mul_pos hn (Nat.pow_pos (by omega))) _
  refine ⟨v,hv,?_⟩
  rw [out _ (large k hk), same_suffix hb move (positive k hk) (positive j (by omega)) same s v hv]
  exact (out _ (large j (by omega))).mp hp

theorem frequent_of_levels {A : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hf : FullLevels A b) : FrequentIntervals A := by
  obtain ⟨s,K,N,H⟩ := compress_prefix hb ha hf
  let W := b^s
  have hw : 0<W := Nat.pow_pos (by omega)
  refine ⟨2*W,K*(2*(N+1)*b)*W+1,by omega,?_⟩
  intro X hX
  let Y := 2*(X+N)
  have hy : Y < b^Y := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb _)
  obtain ⟨t,_,ht,ht'⟩ := crossing (P := fun i => Y < b^i) (by simp; unfold Y; omega) hy
  obtain ⟨j,hj,h⟩ := H (t+1) (by unfold Y at ht'; omega)
  let base := j*b^(t+1)*W
  refine ⟨base+X,by omega,?_,?_⟩
  · have hbound : b^(t+1) ≤ 2*(N+1)*b*X := by
      rw [Nat.pow_succ,Nat.mul_right_comm _ b X, Nat.mul_assoc 2 (N+1), Nat.succ_mul N X]
      exact Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_right N hX; unfold Y at ht; omega)
    rw [Nat.succ_mul]
    apply Nat.add_le_add_right
    unfold base
    rw [Nat.mul_right_comm _ W X, Nat.mul_assoc K]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hj hbound)
  · intro a ha'
    let i := (X+a)/W+1
    have hi : i < b^(t+1) := by
      have := Nat.div_le_self (X+a) W
      unfold Y at ht'
      unfold i
      omega
    obtain ⟨v,hv,hp⟩ := h i hi
    change v < W at hv
    refine ⟨(j*b^(t+1)+i)*W+v,?_,?_,hp⟩
    · have hl : X+a < i*W := by rw [Nat.mul_comm i]; exact Nat.lt_mul_div_succ _ hw
      rw [Nat.add_mul]
      unfold base
      omega
    · have hu : i*W ≤ X+a+W := by
        unfold i
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      rw [Nat.add_mul]
      unfold base
      omega

/-- A positive upper density automatic set has uniformly bounded gaps
on a long interval at every scale. -/
theorem automatic_frequent {A : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) : FrequentIntervals A :=
  frequent_of_levels hb ha (full_levels_of_upper hb ha hd)

theorem FrequentIntervals.lower {A : Nat → Prop} (h : FrequentIntervals A) : LowerDensity A := by
  obtain ⟨D,U,hU,H⟩ := h
  apply Annular.lower
  refine ⟨(U+1)*(D+1)+D,Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _,?_⟩
  intro L hL
  let X := (D+1)*L
  have hx : L ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨u,hlo,hhi,hu⟩ := H X (by omega)
  let P := fun j => u ≤ j ∧ j ≤ u+X+D ∧ A j
  have cover (i : Nat) (hi : i ∈ List.range X) :
      ∃ j, P j ∧ ∃ t, t ≤ D ∧ j-u-t=i := by
    obtain ⟨j,hj,hj',ha⟩ := hu i (List.mem_range.mp hi)
    have := List.mem_range.mp hi
    exact ⟨j,⟨by omega,by omega,ha⟩,j-u-i,by omega,by omega⟩
  obtain ⟨xs,hn,hl,hxs⟩ := count_cover (P := P) (B := D) List.nodup_range
    (fun t j => j-u-t) cover
  rw [List.length_range, Nat.mul_comm] at hl
  refine ⟨xs,hn,Nat.le_of_mul_le_mul_left hl (by omega),?_⟩
  intro j hj
  obtain ⟨h₁,h₂,h₃⟩ := hxs j hj
  rw [Nat.add_mul, Nat.mul_assoc, Nat.succ_mul U]
  have := Nat.le_mul_of_pos_right D hL
  change L ≤ j ∧ j ≤ U*X+X+D*L ∧ A j
  exact ⟨by omega,by omega,h₃⟩

/-- In a fixed base, automatic sets have positive upper density if and
only if they have positive lower density. -/
theorem automatic_density_iff {A : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) : UpperDensity A ↔ LowerDensity A :=
  ⟨fun h => (automatic_frequent hb ha h).lower,LowerDensity.upper⟩

end Collatz
