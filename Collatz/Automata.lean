import Collatz.Windows

/-!
# No proper invariant cut is recognizable by a finite digit automaton

Even sampling on a single arithmetic progression and allowing finitely
many initial errors cannot produce a nonconstant automatic label.
Digits are read most significant first in base b. Using states indexed
by positive prefixes avoids imposing any convention for leading zeros.
-/

namespace Collatz

/-- State reached after reading each positive prefix, a deterministic
transition for appending one digit, and agreement after a cutoff. -/
def EventuallyAutomatic (b : Nat) (P : Nat → Prop) : Prop :=
  ∃ q N : Nat, ∃ state : Nat → Fin q, ∃ next : Fin q → Nat → Fin q, ∃ accept : Fin q → Prop,
    (∀ n, 0 < n → ∀ a, a < b → state (n*b+a) = next (state n) a) ∧
    (∀ n, N ≤ n → (P n ↔ accept (state n)))

/-- Every state realized by a positive prefix has a bounded representative. -/
private theorem bounded_states {q : Nat} (state : Nat → Fin q) :
    ∃ K, ∀ n, 0 < n → ∃ j, 0 < j ∧ j ≤ K ∧ state j = state n := by
  have bound (u : Nat) : ∃ K, ∀ n, 0 < n → (state n).val < u →
      ∃ j, 0 < j ∧ j ≤ K ∧ state j = state n := by
    induction u with
    | zero => exact ⟨0,by intros; omega⟩
    | succ u ih =>
      obtain ⟨K,H⟩ := ih
      by_cases top : ∃ n, 0 < n ∧ (state n).val = u
      · obtain ⟨j,hj,he⟩ := top
        refine ⟨K+j,?_⟩
        intro n hn hlt
        by_cases h : (state n).val=u
        · exact ⟨j,hj,by omega,Fin.ext (he.trans h.symm)⟩
        · obtain ⟨i,hi,hi',he'⟩ := H n hn (by omega)
          exact ⟨i,hi,by omega,he'⟩
      · refine ⟨K,?_⟩
        intro n hn hlt
        have h : (state n).val ≠ u := fun he => top ⟨n,hn,he⟩
        exact H n hn (by omega)
  obtain ⟨K,hK⟩ := bound q
  exact ⟨K,fun n hn => hK n hn (state n).isLt⟩

private theorem same_suffix {q b : Nat} {state : Nat → Fin q} {next : Fin q → Nat → Fin q}
    (hb : 1 < b) (h : ∀ n, 0 < n → ∀ a, a < b → state (n*b+a) = next (state n) a)
    {i j : Nat} (hi : 0 < i) (hj : 0 < j) (he : state i = state j)
    (t s : Nat) (hs : s < b^t) : state (i*b^t+s) = state (j*b^t+s) := by
  have hp : 0 < b := by omega
  induction t generalizing s with
  | zero => simp at hs; simp [hs, he]
  | succ t ih =>
    have hl : s/b < b^t := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.pow_succ] at hs)
    have split (n : Nat) : n*b^(t+1)+s = (n*b^t+s/b)*b+s%b := by
      rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc n, Nat.add_assoc, Nat.mul_comm (s/b), Nat.div_add_mod]
    have pos (n : Nat) (hn : 0<n) : 0 < n*b^t+s/b :=
      Nat.add_pos_left (Nat.mul_pos hn (Nat.pow_pos hp)) _
    rw [split i, split j, h _ (pos i hi) _ (Nat.mod_lt _ hp),
      h _ (pos j hj) _ (Nat.mod_lt _ hp), ih _ hl]

/-- For any finite list of short prefixes, a new prefix can be
distinguished from every one of them. The distinguishing suffixes
have a single prescribed length t once t is sufficiently large. -/
theorem distinguish_prefixes {S : Nat → Prop} (hs : Invariant S)
    {x y : Nat} (hx : 0 < x) (hy : 0 < y) (h₁ : S x) (h₀ : ¬ S y)
    (m r b K : Nat) (hm : 0 < m) (hb : 1 < b) :
    ∃ T, ∀ t, T ≤ t → ∃ n, K < n ∧
      (∀ s, s < b^t → S (r+m*(n*b^t+s))) ∧
      ∀ j, 0 < j → j ≤ K → ∃ s, s < b^t ∧ ¬ S (r+m*(j*b^t+s)) := by
  obtain ⟨N,hN⟩ := component_window hy 0 m r (K+2) hm (by omega)
  refine ⟨N+r,?_⟩
  intro t ht
  let B := b^t
  have hB : t < B := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb t)
  have hmb := Nat.mul_pos hm (show 0 < B by omega)
  obtain ⟨n,hn,hu⟩ := component_block hx (m*B) (m*B) r K hmb
  refine ⟨n,hn,?_,?_⟩
  · intro s hs'
    have h := hu (m*s) (Nat.mul_le_mul_left _ (Nat.le_of_lt hs'))
    rw [show r+m*(n*b^t+s)=r+m*B*n+m*s by unfold B; grind]
    exact (h.iff_of_invariant hs).mp h₁
  · intro j hj hj'
    let X := r+m*B*j
    have hX : N ≤ X := by
      have := Nat.le_mul_of_pos_left B hm
      have := Nat.le_mul_of_pos_right (m*B) hj
      unfold X
      omega
    have hgap : X < (K+2)*(m*B) := by
      have hle := Nat.mul_le_mul_left (m*B) hj'
      have := Nat.le_mul_of_pos_left B hm
      unfold X
      rw [Nat.mul_comm (K+2), Nat.mul_add, Nat.mul_two]
      omega
    obtain ⟨k,hl,hr,hk⟩ := hN X hX
    have he : X = r+m*(j*B) := by unfold X; ac_rfl
    have hlow : j*B < k := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left (he ▸ hl))
    have hhigh : k < j*B+B := by
      apply Nat.lt_of_mul_lt_mul_left (a := m)
      apply Nat.lt_of_add_lt_add_left (n := r)
      rw [Nat.mul_add m, ← Nat.add_assoc, ← he]
      apply Nat.lt_of_mul_lt_mul_left (a := K+2)
      rw [Nat.mul_add (K+2) X]
      have hu : (K+2)*(r+m*k) ≤ (K+2)*X+X := by rw [← Nat.succ_mul]; exact hr
      omega
    refine ⟨k-j*B,by change k-j*B < B; omega,?_⟩
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlow)]
    exact fun h => h₀ (((hk 0 (Nat.zero_le _)).iff_of_invariant hs).mpr h)

/-- A proper invariant cut cannot be recognized in any integral base,
even after passing to one progression and discarding a finite prefix. -/
theorem automatic_rigidity {S : Nat → Prop} (hs : Invariant S)
    (m r b : Nat) (hm : 0 < m) (hb : 1 < b)
    (ha : EventuallyAutomatic b (fun k => S (r+m*k))) :
    ∀ x y, 0 < x → 0 < y → (S x ↔ S y) := by
  obtain ⟨_,N,state,next,accept,move,out⟩ := ha
  obtain ⟨K,hK⟩ := bounded_states state
  have transfer (x y : Nat) (hx : 0<x) (hy : 0<y) (sx : S x) : S y := by
    apply Classical.byContradiction
    intro sy
    obtain ⟨T,hT⟩ := distinguish_prefixes hs hx hy sx sy m r b K hm hb
    let t := T+N
    obtain ⟨n,hn,yes,no⟩ := hT t (by unfold t; omega)
    obtain ⟨j,hj,hj',he⟩ := hK n (by omega)
    obtain ⟨s,hb',hs'⟩ := no j hj hj'
    have ht : N ≤ b^t := Nat.le_trans (by unfold t; omega : N ≤ t)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb t))
    have big (a : Nat) (ha : 0<a) : N ≤ a*b^t+s := Nat.le_trans ht
      (Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_add_right _ _))
    apply hs'
    apply (out _ (big j hj)).mpr
    rw [same_suffix hb move hj (by omega) he t s hb']
    exact (out _ (big n (by omega))).mp (yes s hb')
  exact fun x y hx hy => ⟨transfer x y hx hy,transfer y x hy hx⟩

/-- An exact decision criterion. Recognition is required only for the
indices of convergent starts on one progression, up to finitely many errors. -/
theorem conjecture_iff_automatic (m r b : Nat) (hm : 0 < m) (hb : 1 < b) :
    Conjecture ↔ EventuallyAutomatic b (fun k => Reaches (r+m*k) 1) := by
  constructor
  · intro h
    refine ⟨1,1,fun _ => 0,fun _ _ => 0,fun _ => True,fun _ _ _ _ => rfl,?_⟩
    intro k hk
    exact ⟨fun _ => trivial,fun _ => h _ (Nat.add_pos_right r (Nat.mul_pos hm hk))⟩
  · intro h x hx
    exact (automatic_rigidity reaches_one_invariant m r b hm hb h 1 x (by decide) hx).mp .refl

end Collatz
