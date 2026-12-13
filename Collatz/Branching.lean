import Collatz.Connectivity

/-!
# A quantitative lower bound for each inverse tree

At every odd vertex coprime to three, take two odd preimages under the
accelerated map, one in each nonzero class modulo three. The count concerns
one level at a time. Different levels may overlap, for example at 1.
-/

namespace Collatz

private structure Child (a b : Nat) : Prop where
  odd : b % 2 = 1
  unit : b % 3 ≠ 0
  bound : b ≤ 22 * a
  path : ∃ k : Nat, 3*b+1 = 2^k * a

/-- The first six positive powers of two permute the units modulo nine.
Target 4 or 7 to prescribe the child's residue modulo three. -/
private theorem child_exists {a r : Nat} (ha : a % 3 ≠ 0) (hr : r = 1 ∨ r = 2) :
    ∃ b, Child a b ∧ b % 3 = r := by
  have table : ∀ u : Fin 9, ∀ v : Fin 3, u.val % 3 ≠ 0 → v.val ≠ 0 →
      ∃ j : Fin 6, (2^(j.val+1)*u.val) % 9 = 3*v.val+1 := by decide
  obtain ⟨j, hj⟩ := table ⟨a % 9, by omega⟩ ⟨r, by omega⟩
    (by change a % 9 % 3 ≠ 0; omega)
    (by change r ≠ 0; omega)
  let t := 2^(j.val+1) * a
  have ht : t % 9 = 3*r+1 := by
    simpa only [t, Nat.mul_mod, Nat.mod_mod] using hj
  have he : t % 2 = 0 := by unfold t; rw [Nat.pow_succ', Nat.mul_assoc]; omega
  have hl : t ≤ 64*a :=
    Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2) (show j.val+1 ≤ 6 by omega))
  have heq : 3*(t/3)+1 = t := by omega
  exact ⟨t/3, ⟨by omega, by omega, by omega, j.val+1, heq⟩, by omega⟩

private theorem Child.reaches {a b : Nat} (h : Child a b) : Reaches b a := by
  apply Reaches.prev
  obtain ⟨k, hk⟩ := h.path
  rw [show step b = 3*b+1 by simp [step, h.odd], hk]
  clear hk
  induction k with
  | zero => simpa using (Reaches.refl (x := a))
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    apply Reaches.prev
    simpa [step] using ih

/-- Uniqueness of the odd part of a positive integer. -/
private theorem odd_part {a b i j : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (he : 2^i*a = 2^j*b) : a = b := by
  induction i generalizing j <;> cases j <;>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at he
  · exact he
  · omega
  · omega
  · rename_i i ih j
    exact ih (j := j) (by omega)

private theorem expand {l : List Nat} (hn : l.Nodup)
    (hl : ∀ a ∈ l, a % 2 = 1 ∧ a % 3 ≠ 0) :
    ∃ m : List Nat, m.Nodup ∧ m.length = 2*l.length ∧ ∀ b ∈ m, ∃ a ∈ l, Child a b := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    have hl' := fun y hy => hl y (List.mem_cons.mpr (.inr hy))
    obtain ⟨ha, h3⟩ := hl a (by simp)
    obtain ⟨m, hm, hlen, hmem⟩ := ih hn hl'
    have disjoint {b : Nat} (h : Child a b) : b ∉ m := by
      intro hb
      obtain ⟨x, hx, hxb⟩ := hmem b hb
      obtain ⟨i, hi⟩ := h.path
      obtain ⟨j, hj⟩ := hxb.path
      have he := odd_part ha (hl' x hx).1 (hi.symm.trans hj)
      exact hnot (he ▸ hx)
    obtain ⟨b, hb, hb1⟩ := child_exists h3 (.inl rfl)
    obtain ⟨c, hc, hc2⟩ := child_exists h3 (.inr rfl)
    refine ⟨b :: c :: m, ?_, ?_, ?_⟩
    · simp [List.nodup_cons, show b ≠ c by omega, disjoint hb, disjoint hc, hm]
    · simp only [List.length_cons, hlen]; omega
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact ⟨a, by simp, hb⟩
      · exact ⟨a, by simp, hc⟩
      · obtain ⟨x, hx, hxy⟩ := hmem y hy
        exact ⟨x, List.mem_cons.mpr (.inr hx), hxy⟩

/-- At least 2^d distinct odd vertices at most 22^d times the root
reach it, and all of them are coprime to three. -/
theorem tree_growth {a : Nat} (ha : a % 2 = 1) (h3 : a % 3 ≠ 0) (d : Nat) :
    ∃ l : List Nat, l.Nodup ∧ l.length = 2^d ∧
      ∀ y ∈ l, y % 2 = 1 ∧ y % 3 ≠ 0 ∧ y ≤ 22^d * a ∧ Reaches y a := by
  induction d with
  | zero => exact ⟨[a], by simp [ha, h3, Reaches.refl]⟩
  | succ d ih =>
    obtain ⟨l, hn, hlen, hl⟩ := ih
    obtain ⟨m, hm, hsize, hmem⟩ :=
      expand hn (fun y hy => ⟨(hl y hy).1, (hl y hy).2.1⟩)
    refine ⟨m, hm, by rw [hsize, hlen, Nat.pow_succ'], ?_⟩
    intro b hb
    obtain ⟨x, hx, hxb⟩ := hmem b hb
    obtain ⟨_, _, hbound, hpath⟩ := hl x hx
    refine ⟨hxb.odd, hxb.unit, ?_, hxb.reaches.trans hpath⟩
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans hxb.bound (Nat.mul_le_mul_left 22 hbound)

theorem scale_unit {a : Nat} (ha : a%3 ≠ 0) (i : Nat) : (2^i*a)%3 ≠ 0 := by
  induction i with
  | zero => simpa using ha
  | succ i ih => rw [Nat.pow_succ', Nat.mul_assoc]; omega

/-- Odd predecessors with prescribed nonzero residue, as far out as
desired. The path back to a consists of an odd step and halvings. -/
theorem far_child {a r : Nat} (ha : a%3 ≠ 0) (hr : r=1 ∨ r=2) (M : Nat) :
    ∃ b, M < b ∧ b%2 = 1 ∧ b%3 = r ∧ ∃ j, 3*b+1 = 2^j*a := by
  let u := 3*M+1
  obtain ⟨b,hb,he⟩ := child_exists (scale_unit ha u) hr
  obtain ⟨j,hj⟩ := hb.path
  refine ⟨b,?_,hb.odd,he,j+u,by rw [Nat.pow_add,Nat.mul_assoc,hj]⟩
  have h1 : u < 2^u := Nat.lt_two_pow_self
  have h2 := Nat.le_mul_of_pos_right (2^u) (by omega : 0<a)
  have h3 := Nat.le_mul_of_pos_left (2^u*a) (Nat.two_pow_pos j)
  unfold u at *
  omega

end Collatz
