import Collatz.Automata
import Collatz.Density

/-!
# Large digit cylinders for automatic sets

For fixed base b a prefix j permits b^s suffixes of length s. If a
positive fraction of integers belong to an automatic set along some
sequence, there are arbitrarily large cylinders on which a bounded
number of extra digits always suffices to enter the set.
-/
namespace Collatz

/-- Membership somewhere among the suffixes of length s. -/
def Extension (A : Nat → Prop) (b s j : Nat) : Prop :=
  ∃ u, u < b^s ∧ A (j*b^s+u)

/-- There is one suffix length s that works for all levels. At each
level t, some complete depth-t subtree has an accepted extension of
length s below each of its leaves. -/
def FullLevels (A : Nat → Prop) (b : Nat) : Prop :=
  ∃ s, ∀ t : Nat, ∃ j : Nat, ∀ i, i < b^t → Extension A b s (j*b^t+i)

private theorem finite_patterns (P : Nat → Nat → Prop) (K : Nat) (S : Nat → Prop) :
    ∃ N, ∀ n, S n → ∃ m, m ≤ N ∧ S m ∧ ∀ i, i < K → (P n i ↔ P m i) := by
  induction K generalizing S with
  | zero =>
    by_cases h : ∃ n, S n
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,fun _ _ => ⟨n,Nat.le_refl _,hn,by intro i hi; omega⟩⟩
    · exact ⟨0,fun n hn => False.elim (h ⟨n,hn⟩)⟩
  | succ K ih =>
    obtain ⟨U,hU⟩ := ih (fun n => S n ∧ P n K)
    obtain ⟨V,hV⟩ := ih (fun n => S n ∧ ¬ P n K)
    refine ⟨U+V,?_⟩
    intro n hn
    by_cases h : P n K
    · obtain ⟨m,hm,⟨hs,hp⟩,he⟩ := hU n ⟨hn,h⟩
      refine ⟨m,by omega,hs,?_⟩
      intro i hi
      by_cases hlast : i=K
      · subst i; exact iff_of_true h hp
      · exact he i (by omega)
    · obtain ⟨m,hm,⟨hs,hp⟩,he⟩ := hV n ⟨hn,h⟩
      refine ⟨m,by omega,hs,?_⟩
      intro i hi
      by_cases hlast : i=K
      · subst i; exact iff_of_false h hp
      · exact he i (by omega)

/-- All suffix lengths together induce only finitely many tests on prefixes. -/
private theorem finite_extensions {A : Nat → Prop} {b : Nat} (hb : 1 < b)
    (ha : EventuallyAutomatic b A) :
    ∃ N, ∀ s, ∃ u, u ≤ N ∧ ∀ j, Extension A b s j ↔ Extension A b u j := by
  obtain ⟨_,M,state,next,accept,move,out⟩ := ha
  obtain ⟨K,hK⟩ := bounded_states state
  have equiv {s j k : Nat} (hs : M ≤ s) (hj : 0 < j) (hk : 0 < k) (he : state j=state k) :
      Extension A b s j ↔ Extension A b s k := by
    have large (n : Nat) (hn : 0<n) (v : Nat) : M ≤ n*b^s+v := by
      have hle : M ≤ b^s := Nat.le_trans hs
        (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb _))
      exact Nat.le_trans hle (Nat.le_trans (Nat.le_mul_of_pos_left _ hn) (Nat.le_add_right _ _))
    unfold Extension
    apply exists_congr
    intro v
    by_cases hv : v < b^s
    · rw [out _ (large j hj v), out _ (large k hk v), same_suffix hb move hj hk he s v hv]
    · simp [hv]
  obtain ⟨N,H⟩ := finite_patterns (Extension A b) (K+1) (fun s => M ≤ s)
  refine ⟨N+M,?_⟩
  intro s
  by_cases hs : M ≤ s
  · obtain ⟨u,hu,hm,h⟩ := H s hs
    refine ⟨u,by omega,?_⟩
    intro j
    by_cases hj : j = 0
    · exact h j (by omega)
    obtain ⟨k,hk,hk',he⟩ := hK j (by omega)
    rw [equiv hs (by omega) hk he.symm, equiv hm (by omega) hk he.symm]
    exact h k (by omega)
  · exact ⟨s,by omega,fun _ => Iff.rfl⟩

/-- Without full levels, at a uniform finite depth every prefix has a
descendant whose entire remaining cylinder is missed. -/
theorem automatic_holes {A : Nat → Prop} {b : Nat} (hb : 1 < b)
    (ha : EventuallyAutomatic b A) (hn : ¬FullLevels A b) :
    ∃ L, 0 < L ∧ ∀ s j, ∃ i, i < b^L ∧ ¬ Extension A b s (j*b^L+i) := by
  let Hole (s L : Nat) := ∀ j, ∃ i, i < b^L ∧ ¬ Extension A b s (j*b^L+i)
  have exists_hole (s : Nat) : ∃ L, Hole s L := by
    obtain ⟨L,hL⟩ := Classical.not_forall.mp (fun h => hn ⟨s,h⟩)
    refine ⟨L,?_⟩
    intro j
    obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hj => hL ⟨j,hj⟩)
    exact ⟨i,Classical.byContradiction (fun he => hi fun hl => False.elim (he hl)),
      fun h => hi (fun _ => h)⟩
  have mono {s L R : Nat} (h : Hole s L) (hle : L ≤ R) : Hole s R := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    intro j
    obtain ⟨i,hi,he⟩ := h (j*b^d)
    refine ⟨i,Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
    rwa [Nat.add_comm L d,Nat.pow_add,← Nat.mul_assoc]
  have bound (N : Nat) : ∃ L, 0 < L ∧ ∀ s, s ≤ N → Hole s L := by
    induction N with
    | zero =>
      obtain ⟨L,hL⟩ := exists_hole 0
      refine ⟨L+1,by omega,?_⟩
      intro s hs
      rw [show s=0 by omega]
      exact mono hL (by omega)
    | succ N ih =>
      obtain ⟨L,hp,hL⟩ := ih
      obtain ⟨M,hM⟩ := exists_hole (N+1)
      refine ⟨L+M,by omega,?_⟩
      intro s hs
      by_cases he : s=N+1
      · rw [he]; exact mono hM (by omega)
      · exact mono (hL s (by omega)) (by omega)
  obtain ⟨N,H⟩ := finite_extensions hb ha
  obtain ⟨L,hp,hL⟩ := bound N
  refine ⟨L,hp,?_⟩
  intro s j
  obtain ⟨u,hu,he⟩ := H s
  obtain ⟨i,hi,hole⟩ := hL u hu j
  exact ⟨i,hi,fun h => hole ((he _).mp h)⟩

end Collatz
