import Collatz.Past

/-!
# Reading ternary digits from finite predecessor trees

Five further layers always suffice for another digit on units modulo
three. Two layers find a fork. Two more avoid an odd predecessor
divisible by three. One reads the new digit from the odd predecessor.
-/
namespace Collatz

private theorem halve_mod {x y d : Nat} (h : (2*x)%3^d=(2*y)%3^d) :
    x%3^d=y%3^d := cancel_double (by rw [Nat.pow_mod]; simp) _ _ h

private theorem fork_child {x : Nat} (hx : x%6=4) : step (x/3)=x := by
  unfold step
  split <;> omega

private theorem match_even {D x y : Nat} (h : SamePast (D+1) x y) (hD : 3 ≤ D)
    (hx : x%6=4) (hq : x/3%3=0) : SamePast D (2*x) (2*y) := by
  have hy := h.fork.mp hx
  obtain ⟨a,ha,hs⟩ := h.2.1 _ (fork_child hx)
  obtain ⟨b,hb,ht⟩ := h.2.1 _ (step_double x)
  have := hs.mod_three hD
  have := ht.mod_three hD
  have := predecessor_cases ha
  have := predecessor_cases hb
  have eq : b=2*y := by omega
  rwa [← eq]

private theorem read_child {D d x y : Nat}
    (H : ∀ {p q}, SamePast D p q → p%3 ≠ 0 → p%3^d=q%3^d)
    (h : SamePast (D+1) x y) (hx : x%6=4) (hu : x/3%3≠0) :
    x%3^(d+1)=y%3^(d+1) := by
  have hy := h.fork.mp hx
  have hx' := H (h.restrict (by omega)) (by omega)
  have even : (2*x)%3^d=(2*y)%3^d := by rw [Nat.mul_mod,hx',← Nat.mul_mod]
  obtain ⟨a,ha,hs⟩ := h.2.1 _ (fork_child hx)
  have odd : (x/3)%3^d=(y/3)%3^d := by
    have hh := H hs hu
    rcases predecessor_cases ha with he|he
    · rw [he,← even] at hh
      obtain ⟨b,hb,ht⟩ := h.2.2 _ (fork_child hy)
      rcases predecessor_cases hb with eb|eb
      · rw [eb] at ht
        exact hh.trans (H ht (by omega))
      · rw [show b=x/3 by omega] at ht
        exact H ht hu
    · rwa [show a=y/3 by omega] at hh
  calc
    _ = (3*(x/3)+1)%3^(d+1) := by rw [show 3*(x/3)+1=x by omega]
    _ = (3*(y/3)+1)%3^(d+1) := by
      rw [Nat.pow_succ',Nat.add_mod,Nat.mul_mod_mul_left,odd,
        ← Nat.mul_mod_mul_left,← Nat.add_mod]
    _ = _ := by rw [show 3*(y/3)+1=y by omega]

private theorem read_fork {D d x y : Nat} (hD : 3 ≤ D)
    (H : ∀ {p q}, SamePast D p q → p%3 ≠ 0 → p%3^d=q%3^d)
    (h : SamePast (D+3) x y) (hx : x%6=4) : x%3^(d+1)=y%3^(d+1) := by
  by_cases hu : x/3%3≠0
  · exact read_child H (h.restrict (by omega)) hx hu
  have h₂ := match_even h (by omega) hx (by omega)
  have h₄ := h₂.double (by omega)
  apply halve_mod
  apply halve_mod
  have e : 2*(2*x)/3 = 4*(x/3)+1 := by omega
  exact read_child H h₄ (by omega) (by rw [e]; omega)

/-- An explicit modulus forced by matching finite backward trees. -/
theorem SamePast.unit_mod {x y d : Nat} (h : SamePast (5*d+3) x y) (hu : x%3≠0) :
    x%3^d=y%3^d := by
  induction d generalizing x y with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    let D := 5*d+3
    have hD : 3 ≤ D := by unfold D; omega
    have g : SamePast (D+5) x y := h.restrict (by unfold D; omega)
    by_cases hx : x%6=4
    · exact read_fork hD ih (g.restrict (by omega)) hx
    apply halve_mod
    have h₂ := g.double hx
    by_cases he : 2*x%6=4
    · exact read_fork hD ih (h₂.restrict (by omega)) he
    apply halve_mod
    have hx' : x%3=1 := by
      rw [show 6=2*3 by rfl,Nat.mul_mod_mul_left] at he
      omega
    have hx'' : 2*(2*x)%6=4 := by
      rw [show 6=2*3 by rfl,Nat.mul_mod_mul_left,Nat.mul_mod 2 x 3,hx']
    exact read_fork hD ih (h₂.double he) hx''

/-- Full predecessor trees distinguish all units. The only ambiguity
left by predecessor trees alone is the family of multiples of three. -/
theorem all_past_iff {x y : Nat} :
    (∀ d, SamePast d x y) ↔ x=y ∨ x%3=0 ∧ y%3=0 := by
  constructor
  · intro h
    by_cases hu : x%3=0
    · exact .inr ⟨hu,((h 3).mod_three (by decide)).symm.trans hu⟩
    have hbig : x+y < 3^(x+y) :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
    have he := (h (5*(x+y)+3)).unit_mod hu
    rw [Nat.mod_eq_of_lt (show x < 3^(x+y) by omega),
      Nat.mod_eq_of_lt (show y < 3^(x+y) by omega)] at he
    exact .inl he
  · rintro (rfl|⟨hx,hy⟩)
    · intro d
      induction d generalizing x with
      | zero => trivial
      | succ d ih => exact ⟨Iff.rfl,fun p hp => ⟨p,hp,ih⟩,fun q hq => ⟨q,hq,ih⟩⟩
    · exact multiples_same_past hx hy

end Collatz
