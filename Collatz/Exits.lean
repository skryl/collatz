import Collatz.Returns

/-!
# Exact component decomposition after deleting 1 through N

A surviving piece has one well-defined first entry into the deleted
set, or it avoids that set forever. Two avoiding pieces in the same
original component necessarily coincide.
-/
namespace Collatz

/-- y is the first vertex at or below the cutoff on the path from x. -/
inductive FirstExit (N : Nat) : Nat → Nat → Prop where
  | here {x : Nat} (h : x ≤ N) : FirstExit N x x
  | prev {x y : Nat} (hx : N<x) (h : FirstExit N (step x) y) : FirstExit N x y

def Gate (N y : Nat) : Prop := y ≤ N ∧ N < 2*y

def Stays (N x : Nat) : Prop := ∀ y, Reaches x y → N < y

theorem FirstExit.unique {N x y z : Nat} (h : FirstExit N x y) (g : FirstExit N x z) :
    y=z := by
  induction h with
  | here _ => cases g <;> omega
  | prev _ _ ih =>
    cases g with
    | here _ => omega
    | prev _ g => exact ih g

theorem FirstExit.le {N x y : Nat} (h : FirstExit N x y) : y ≤ N := by
  induction h with
  | here h => exact h
  | prev _ _ ih => exact ih

theorem FirstExit.reaches {N x y : Nat} (h : FirstExit N x y) : Reaches x y := by
  induction h with
  | here _ => exact .refl
  | prev _ _ ih => exact .prev ih

theorem exit_invariant (N y : Nat) : TailInvariant N (fun x => FirstExit N x y) := by
  intro n hn _
  refine ⟨?_,FirstExit.prev hn⟩
  intro h
  cases h with
  | here _ => omega
  | prev _ h => exact h

theorem Gate.exit {N y : Nat} (h : Gate N y) : FirstExit N (2*y) y :=
  .prev h.2 (by rw [step_double]; exact .here h.1)

theorem exit_iff_gate {N x y : Nat} (hx : N<x) :
    FirstExit N x y ↔ Gate N y ∧ Tail N x (2*y) := by
  constructor
  · intro h
    induction h with
    | here _ => omega
    | @prev u v hu g ih =>
      by_cases hs : N<step u
      · have ht := ih hs
        exact ⟨ht.1,(tail_step hu hs).trans ht.2⟩
      · have hv : v=step u := g.unique (.here (by omega))
        have he : u=2*v := by
          have := g.le
          have := predecessor_cases hv.symm
          omega
        rw [← he]
        exact ⟨⟨g.le,by omega⟩,.refl hu⟩
  · rintro ⟨hg,h⟩
    exact (h.iff_of (exit_invariant N y)).mpr hg.exit

/-- The gates have distinct surviving components, independently of
which gates were connected before deletion. -/
theorem gate_components {N x y : Nat} (hx : Gate N x) (hy : Gate N y) :
    Tail N (2*x) (2*y) ↔ x=y := by
  constructor
  · intro h
    exact hx.exit.unique ((h.iff_of (exit_invariant N y)).mpr hy.exit)
  · rintro rfl; exact .refl hx.2

theorem stays_iff {N x : Nat} : Stays N x ↔ ¬ ∃ y, FirstExit N x y := by
  constructor
  · rintro h ⟨y,hy⟩
    exact Nat.not_lt_of_ge hy.le (h _ hy.reaches)
  · intro h y hy
    induction hy with
    | refl => exact Nat.lt_of_not_ge fun he => h ⟨_,.here he⟩
    | @prev z _ _ ih =>
      apply ih
      rintro ⟨a,ha⟩
      by_cases h₁ : N < z
      · exact h ⟨a,.prev h₁ ha⟩
      · exact h ⟨_,.here (by omega)⟩

theorem Stays.above {N x : Nat} (h : Stays N x) : N<x := h _ .refl

theorem Stays.tail {N x y : Nat} (h : Stays N x) (hy : Reaches x y) : Tail N x y := by
  induction hy with
  | refl => exact .refl h.above
  | prev _ ih =>
    exact (tail_step h.above (h _ (.prev .refl))).trans (ih (fun _ g => h _ (.prev g)))

theorem Stays.transfer {N x y : Nat} (h : Stays N x) (hy : Tail N x y) : Stays N y := by
  apply stays_iff.mpr
  rintro ⟨u,hu⟩
  exact stays_iff.mp h ⟨u,(hy.iff_of (exit_invariant N u)).mpr hu⟩

theorem Stays.rich {N x : Nat} (h : Stays N x) : Rich N x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,_,_,_,hs,hr⟩ := (thin_iff h.above).mp hn
  exact Nat.not_lt_of_ge hs (h.transfer hr _ (.prev .refl))

/-- At most one avoiding piece per original component. -/
theorem stays_connected {N x y : Nat} (hx : Stays N x) (hy : Stays N y) (h : Linked x y) :
    Tail N x y := by
  obtain ⟨_,fx,fy⟩ := (linked_iff_meet h.pos.1 h.pos.2).mp h
  exact (hx.tail fx).trans (hy.tail fy).symm

theorem tail_partition {N x y : Nat} (hx : N<x) (hy : N<y) :
    Tail N x y ↔
      (∃ a, Gate N a ∧ FirstExit N x a ∧ FirstExit N y a) ∨
      (Linked x y ∧ Stays N x ∧ Stays N y) := by
  constructor
  · intro h
    by_cases he : ∃ a, FirstExit N x a
    · obtain ⟨a,ha⟩ := he
      exact .inl ⟨a,((exit_iff_gate hx).mp ha).1,ha,(h.iff_of (exit_invariant N a)).mp ha⟩
    · have hs := stays_iff.mpr he
      exact .inr ⟨h.linked,hs,hs.transfer h⟩
  · rintro (⟨a,_,ha,hb⟩|⟨h,hs,ht⟩)
    · exact ((exit_iff_gate hx).mp ha).2.trans ((exit_iff_gate hy).mp hb).2.symm
    · exact stays_connected hs ht h

theorem gate_rich_iff {N a : Nat} (ha : Gate N a) : Rich N (2*a) ↔ a%3≠0 := by
  constructor
  · rintro ⟨y,hy,hu⟩ hm
    have he := (ray_iff ha.2 (by omega) (by rw [step_double]; exact ha.1)).mp hy
    exact hu (he.multiple (by omega))
  · exact fun h => ⟨_,.refl ha.2,by omega⟩

theorem periodic_return {a y : Nat} (h : Reaches (step a) a) (hy : Reaches a y) :
    Reaches y a := by
  obtain ⟨p,hp⟩ := h.atTime
  have he : steps (1+p) a=a := by rw [steps_add]; exact hp
  have loop (k : Nat) : steps (k*(1+p)) a=a := by
    induction k with
    | zero => simp [steps]
    | succ k ih => rw [Nat.succ_mul,steps_add,ih,he]
  obtain ⟨i,rfl⟩ := hy.atTime
  have hle : i ≤ i*(1+p) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
  exact Reaches.of_eq (t := k) (by rw [← steps_add,← hk,loop])

theorem reaches_cycle {x a : Nat} (h : Linked x a) (ha : Reaches (step a) a) :
    Reaches x a := by
  obtain ⟨_,hx,hy⟩ := (linked_iff_meet h.pos.1 h.pos.2).mp h
  exact hx.trans (periodic_return ha hy)

/-- Exactly the escaping components have an avoiding piece at every
cutoff. In a cyclic component the extra piece disappears as soon as
one cycle vertex is deleted. -/
theorem escapes_iff_avoiding {x : Nat} (hx : 0<x) :
    Escapes x ↔ ∀ N, ∃ a, Linked x a ∧ Stays N a := by
  constructor
  · intro h N
    obtain ⟨j,hj⟩ := h N
    refine ⟨_,(steps_reach j x).linked hx,?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := hy.atTime
    rw [← steps_add]
    exact hj _ (by omega)
  · intro h
    apply no_repeat_iff_escapes.mp
    apply (no_repeat_iff_acyclic hx).mpr
    rintro ⟨a,ha,hc⟩
    obtain ⟨b,hb,hs⟩ := h a
    exact Nat.lt_irrefl _ (hs a (reaches_cycle (hb.symm.trans ha) hc))

/-- The gate representatives exhaust the surviving graph at each
positive cutoff exactly under Collatz. -/
theorem conjecture_iff_gates :
    Conjecture ↔ ∀ N, 0<N → ∀ x, N<x → ∃ y, Gate N y ∧ Tail N x (2*y) := by
  constructor
  · intro h N hN x hx
    have hn : ¬ Stays N x := fun hs => Nat.not_lt_of_ge hN (hs 1 (h x (by omega)))
    obtain ⟨y,hy⟩ := Classical.byContradiction fun he => hn (stays_iff.mpr he)
    exact ⟨y,(exit_iff_gate hx).mp hy⟩
  · intro h x hx
    by_cases hx' : 1<x
    · obtain ⟨y,hy,ht⟩ := h 1 (by decide) x hx'
      have he : y=1 := by obtain ⟨_,_⟩ := hy; omega
      rw [← he]
      exact ((exit_iff_gate hx').mpr ⟨hy,ht⟩).reaches
    · rw [show x=1 by omega]; exact .refl

end Collatz
