import Collatz.Rigidity

/-!
# Which triples can pairwise incidence create?

Every three pairwise co-occurring vertices form a triple themselves.
No fourth vertex can be adjacent to all three. In particular, forgetting
which incident pairs came from the same triple loses no information.
-/
namespace Collatz

theorem return_three {x : Nat} (hx : 0<x) :
    step (step (step x))=x ↔ x=1 ∨ x=2 ∨ x=4 := by
  unfold step
  split <;> split <;> split <;> omega

/-- Within one parity class modulo 2^d, T^d is affine. Once its
difference from the identity and its slope point the same way, it
cannot cross the diagonal further out in this class. -/
private theorem small_return {d x : Nat} (hx : 0<x) (h : steps d x=x)
    (check : ∀ i : Fin (2^d),
      let r := i.val
      let a := steps d r
      let b := steps d (r+2^d)
      (0<r → a=r → r=1 ∨ r=2 ∨ r=4) ∧
      ((b<r+2^d ∧ b≤a+2^d) ∨ (r+2^d<b ∧ a+2^d≤b))) :
    x=1 ∨ x=2 ∨ x=4 := by
  let r := x%2^d
  let k := x/2^d
  obtain ⟨c,_,_,hf⟩ := steps_affine d r
  have hd : x=r+2^d*k := (Nat.mod_add_div _ _).symm
  have hh : steps d (r+2^d)=steps d r+c := by simpa using hf 1
  have ht : steps d r+c*k=r+2^d*k := by rw [← hf,← hd,h]
  have H := check ⟨r,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  simp only [hh] at H
  generalize k=K at ht hd
  cases K with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hd ht
    exact hd.symm ▸ H.1 (by omega) ht
  | succ n =>
    rw [Nat.mul_succ,Nat.mul_succ] at ht
    rcases H.2 with ⟨_,hl⟩|⟨_,hl⟩
    · have := Nat.mul_le_mul_right n (Nat.le_of_add_le_add_left hl)
      omega
    · have := Nat.mul_le_mul_right n (Nat.le_of_add_le_add_left hl)
      omega

set_option maxRecDepth 4096 in
theorem no_five_return {x : Nat} (hx : 0<x) :
    step (step (step (step (step x))))≠x := by
  intro h
  rcases small_return (d := 5) hx h (by decide) with rfl|rfl|rfl <;>
    simp [step] at h

set_option maxRecDepth 4096 in
theorem six_return {x : Nat} (hx : 0<x) (h : step (step (step (step (step (step x)))))=x) :
    step (step (step x))=x := by
  exact (return_three hx).mpr (small_return (d := 6) hx h (by decide))

theorem Together.ne {x y : Nat} (h : Together x y) : x≠y := by
  obtain ⟨_,he,_⟩ := h
  exact he

private def Short (x y : Nat) : Prop := step x=y ∨ step (step x)=y

private theorem short_pair {x y : Nat} (h : Together x y) : Short x y ∨ Short y x := by
  have := h.arc
  unfold Short
  grind

private theorem source {x y z : Nat} (hx : 0<x) (h : Short x y) (g : Short x z)
    (e : y≠z) : Triple x y z := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl
  · exact False.elim (e rfl)
  · exact triple_step hx
  · exact (triple_step hx).rotate.rotate.swap
  · exact False.elim (e rfl)

private theorem circuit {x y z : Nat} (hx : 0<x) (h : Short x y) (g : Short y z)
    (k : Short z x) : Triple x y z := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> rcases k with e|e
  · exact triple_step hx
  · exact False.elim (no_four_return hx e)
  · exact False.elim (no_four_return hx e)
  · exact False.elim (no_five_return hx e)
  · exact False.elim (no_four_return hx e)
  · exact False.elim (no_five_return hx e)
  · exact False.elim (no_five_return hx e)
  · rw [six_return hx e]
    exact (triple_step hx).rotate.rotate.swap

/-- The triangles of the co-occurrence graph are exactly the hyperedges. -/
theorem triple_iff_triangle {x y z : Nat} :
    Triple x y z ↔ Together x y ∧ Together y z ∧ Together z x := by
  constructor
  · intro h
    exact ⟨⟨_,h⟩,⟨_,h.rotate⟩,⟨_,h.rotate.rotate⟩⟩
  · rintro ⟨h,g,k⟩
    rcases short_pair h with a|a <;> rcases short_pair g with b|b <;>
      rcases short_pair k with c|c
    · exact circuit h.pos.1 a b c
    · exact source h.pos.1 a c g.ne
    · exact (source k.pos.1 c b h.ne).rotate
    · exact source h.pos.1 a c g.ne
    · exact (source g.pos.1 b a k.ne).rotate.rotate
    · exact (source g.pos.1 b a k.ne).rotate.rotate
    · exact (source k.pos.1 c b h.ne).rotate
    · exact (circuit g.pos.1 a c b).swap

/-- At least one pair of each triple occurs in no other triple. -/
theorem Triple.private_pair {x y z : Nat} (h : Triple x y z) :
    ¬ Shared x y ∨ ¬ Shared y z ∨ ¬ Shared z x := by
  by_cases a : Shared x y
  · by_cases b : Shared y z
    · refine .inr (.inr ?_)
      intro c
      have ha := a.adjacent
      have hb := b.adjacent
      have hc := c.adjacent
      have hx := (show Together x y from ⟨_,h⟩).pos.1
      obtain ⟨e,f,g,_⟩ := h
      have he : step (step (step x))=x := by grind
      have h₀ : x=1 ∨ y=1 ∨ z=1 := by
        have hh : step (step x)=1 ∨ step x=1 ∨ x=1 := by
          rcases (return_three hx).mp he with rfl|rfl|rfl <;> decide
        grind
      rcases h₀ with rfl|rfl|rfl
      · exact bare_one _ a
      · exact bare_one _ b
      · exact bare_one _ c
    · exact .inr (.inl b)
  · exact .inl a

theorem no_four_clique {x y z w : Nat} (h : Triple x y z)
    (a : Together x w) (b : Together y w) (c : Together z w) : False := by
  obtain ⟨f,g,k⟩ := triple_iff_triangle.mp h
  rcases h.private_pair with e|e|e
  · exact e ⟨z,w,c.ne,h,triple_iff_triangle.mpr ⟨f,b,a.symm⟩⟩
  · exact e ⟨x,w,a.ne,h.rotate,triple_iff_triangle.mpr ⟨g,c,b.symm⟩⟩
  · exact e ⟨y,w,b.ne,h.rotate.rotate,triple_iff_triangle.mpr ⟨k,a,c.symm⟩⟩

theorem together_rigidity {f : Nat → Nat} (hi : Function.Injective f)
    (hs : Function.Surjective f) (h : ∀ x y, Together (f x) (f y) ↔ Together x y)
    (n : Nat) : f n=n := by
  refine triple_rigidity ⟨hi,hs,?_⟩ n
  intro x y z
  rw [triple_iff_triangle,triple_iff_triangle,h,h,h]

end Collatz
