import Collatz.Width
import Collatz.Fragment

/-!
In the interval [M,3M], an odd input that stays inside is below 2M
and an even one is at least 2M. Each branch preserves order and the two
images are interchanged. This restricts a length-k parity trace to a
chain of at most k+1 possible vectors of partial odd counts.
-/
namespace Collatz

def Inside (M x k : Nat) : Prop :=
  ∀ j ≤ k, M ≤ orbit x j ∧ orbit x j ≤ 3*M

theorem inside_now {M x k : Nat} (h : Inside M x k) : M ≤ x ∧ x ≤ 3*M :=
  h 0 (Nat.zero_le _)

theorem inside_lower {M x k : Nat} (h : Inside M x (k+1)) : Inside M x k :=
  fun j hj => h j (by omega)

theorem inside_tail {M x k i : Nat} (h : Inside M x (i+k)) :
    Inside M (orbit x i) k := by
  intro j hj
  rw [orbit, ← run_add]
  exact h _ (by omega)

theorem inside_step {M x k : Nat} (h : Inside M x k) {i : Nat} (hi : i < k) :
    M ≤ step (orbit x i) ∧ step (orbit x i) ≤ 3*M :=
  h (i+1) hi

/-- At a common time, the count difference records the order of the
    two heights. The starts are ordered but the images can cross. -/
theorem inside_comparison {M x y k : Nat} (xy : x < y)
    (hx : Inside M x k) (hy : Inside M y k) :
    (orbit x k < orbit y k ∧ odds x k = odds y k) ∨
    (orbit y k < orbit x k ∧ odds x k = odds y k + 1) := by
  induction k with
  | zero => exact Or.inl ⟨xy,rfl⟩
  | succ k ih =>
    have a := ih (inside_lower hx) (inside_lower hy)
    have b := hx k (by omega)
    have c := hy k (by omega)
    have e := inside_step hx (Nat.lt_succ_self k)
    have f := inside_step hy (Nat.lt_succ_self k)
    change (step (orbit x k) < step (orbit y k) ∧ _) ∨
      (step (orbit y k) < step (orbit x k) ∧ _)
    rw [odds, odds]
    by_cases u : orbit x k % 2 = 0 <;> by_cases v : orbit y k % 2 = 0 <;>
      simp only [step,u,v,↓reduceIte] at e f ⊢ <;> omega

def traceScore (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => traceScore x k + odds x (k+1)

theorem trace_chain {M x y k : Nat} (xy : x < y)
    (hx : Inside M x k) (hy : Inside M y k) :
    traceScore y k ≤ traceScore x k ∧ traceScore x k ≤ traceScore y k + k ∧
    (traceScore x k = traceScore y k → code x k = code y k ∧ odds x k = odds y k) := by
  induction k with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨l,r,h⟩ := ih (inside_lower hx) (inside_lower hy)
    have a := inside_comparison xy hx hy
    rw [traceScore, traceScore]
    refine ⟨by omega, by omega, ?_⟩
    intro e
    obtain ⟨hc,ho⟩ := h (by omega)
    have g : odds x (k+1) = odds y (k+1) := by omega
    refine ⟨?_,g⟩
    rw [odds, odds, ho] at g
    rw [code, code, hc, Nat.add_left_cancel g]

theorem trace_pair {M x y k : Nat} (wide : 2*M < 2^k)
    (hx : Inside M x k) (hy : Inside M y k) :
    traceScore x k ≤ traceScore y k + k ∧
      (traceScore x k = traceScore y k → x = y) := by
  have inj (eq : code x k = code y k) : x = y := by
    have a := inside_now hx
    have b := inside_now hy
    have e := (code_eq_iff x y k).mp eq
    exact mod_separates (d := 2^k-1) (by omega) (by omega)
      (by rwa [Nat.sub_add_cancel (Nat.two_pow_pos k)])
  rcases Nat.lt_trichotomy x y with lt|eq|gt
  · obtain ⟨_,r,h⟩ := trace_chain lt hx hy
    exact ⟨r,fun z => inj (h z).1⟩
  · subst y; exact ⟨by omega,fun _ => rfl⟩
  · obtain ⟨l,_,h⟩ := trace_chain gt hy hx
    exact ⟨by omega,fun z => inj (h z.symm).1.symm⟩

theorem corridor_capacity {M k : Nat} (wide : 2*M < 2^k) :
    count (3*M+1) (fun x => Inside M x k) ≤ k+1 := by
  rw [← count_all (k+1)]
  apply count_injection (fun x => traceScore x k % (k+1))
    (fun _ _ _ => ⟨Nat.mod_lt _ (by omega),True.intro⟩)
  intro x _ y _ hx hy e
  obtain ⟨l,h⟩ := trace_pair wide hx hy
  exact h (mod_separates l (trace_pair wide hy hx).1 e)

end Collatz
