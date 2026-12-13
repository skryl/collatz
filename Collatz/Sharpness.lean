import Collatz.Expansion
import Collatz.TailWindows

/-!
# Sharpness in every component

Choose even a with 13a congruent to 16 modulo a high power of three.
Writing a=3b+1, the five vertices a,b,2b,4b,8b give a section of the
path. The next section starts at 16b. The congruence persists with
one fewer digit. Each section contributes at most two side vertices
to the boundary in the hypergraph on units.
-/
namespace Collatz

private structure Strip (N a n : Nat) (s f g : List Nat) : Prop where
  distinct : s.Nodup
  size : s.length = 5*n
  side : f.length = n+1
  side₂ : g.length = n+2
  base : a ∈ s ∨ a ∈ f
  inside : ∀ x ∈ s, Tail N a x ∧ x%3≠0 ∧ a≤3*x+1 ∧ (x%2=0 → a<2*x)
  down : ∀ x ∈ s, step x ∈ s ∨ step x=step a
  up : ∀ y, y%3≠0 → step y ∈ s → y ∈ s ∨ y ∈ f
  up₂ : ∀ y, y%3≠0 → step y ∈ f → y ∈ g

set_option maxHeartbeats 500000 in
private theorem strip {N a k : Nat} (n : Nat) (ha : 4*N+16<a) (he : a%2=0)
    (hk : 13*a=16+3^(n+2)*k) : ∃ s f g, Strip N a n s f g := by
  induction n generalizing a k with
  | zero =>
    refine ⟨[],[a],[2*a,a/3],⟨by simp,rfl,rfl,rfl,by simp,by simp,by simp,by simp,?_⟩⟩
    intro y _ hy
    simp only [List.mem_singleton] at hy
    have := predecessor_cases hy
    simp
    omega
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hk
    let b := a/3
    have hab : a=3*b+1 := by unfold b; omega
    have hb : b%18=7 := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ' (n := n),Nat.mul_assoc 3 (3^n)] at hk
      omega
    have hstep : step b=a := by simp [step,show b%2=1 by omega,hab]
    have ht : Tail N a b := by
      have h := tail_step (N := N) (x := b) (by omega) (by rw [hstep]; omega)
      rw [hstep] at h
      exact h.symm
    have ht₂ := ht.trans (tail_double ht.above.2)
    have ht₄ := ht₂.trans (tail_double ht₂.above.2)
    rw [← Nat.mul_assoc] at ht₄
    have ht₈ := ht₄.trans (tail_double ht₄.above.2)
    rw [← Nat.mul_assoc] at ht₈
    have ht₁₆ := ht₈.trans (tail_double ht₈.above.2)
    rw [← Nat.mul_assoc] at ht₁₆
    have h' : 13*(16*b)=16+3^(n+2)*(16*k) := by
      rw [Nat.mul_left_comm (3^(n+2)) 16 k]
      omega
    obtain ⟨s,f,g,h⟩ := ih (a := 16*b) (by omega) (by omega) h'
    refine ⟨a::b::2*b::4*b::8*b::s,2*a::f,4*a::g,⟨?_,?_,?_,?_,by simp,?_,?_,?_,?_⟩⟩
    · have sep (y) (hy : y∈s) : y≠a ∧ y≠b ∧ y≠2*b ∧ y≠4*b ∧ y≠8*b := by
        obtain ⟨_,_,_,_⟩ := h.inside y hy
        omega
      have na : a∉s := fun e => (sep a e).1 rfl
      have nb : b∉s := fun e => (sep b e).2.1 rfl
      have n₂ : 2*b∉s := fun e => (sep _ e).2.2.1 rfl
      have n₄ : 4*b∉s := fun e => (sep _ e).2.2.2.1 rfl
      have n₈ : 8*b∉s := fun e => (sep _ e).2.2.2.2 rfl
      simp [List.nodup_cons,na,nb,n₂,n₄,n₈,h.distinct]
      omega
    · simp only [List.length_cons,h.size]; omega
    · simp only [List.length_cons,h.side]
    · simp only [List.length_cons,h.side₂]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|hy
      · exact ⟨.refl (by omega),by omega,by omega,by omega⟩
      · exact ⟨ht,by omega,by omega,by omega⟩
      · exact ⟨ht₂,by omega,by omega,by omega⟩
      · exact ⟨ht₄,by omega,by omega,by omega⟩
      · exact ⟨ht₈,by omega,by omega,by omega⟩
      · obtain ⟨hh,hu,_,_⟩ := h.inside y hy
        exact ⟨ht₁₆.trans hh,hu,by omega,by omega⟩
    · intro y hy
      simp only [List.mem_cons] at hy ⊢
      rcases hy with rfl|rfl|rfl|rfl|rfl|hy
      · exact .inr rfl
      · exact .inl (.inl hstep)
      · rw [step_double]; simp
      · have : step (4*b)=2*b := by unfold step; split <;> omega
        simp [this]
      · have : step (8*b)=4*b := by unfold step; split <;> omega
        simp [this]
      · rcases h.down _ hy with q|q
        · simp [q]
        · have e : step (16*b)=8*b := by unfold step; split <;> omega
          simp [q,e]
    · intro y hu hy
      simp only [List.mem_cons] at hy ⊢
      rcases hy with q|q|q|q|q|q
      · have eq : y=2*a ∨ y=b := by have := predecessor_cases q; omega
        grind
      · have eq : y=2*b := by have := predecessor_cases q; omega
        simp [eq]
      · have eq : y=4*b := by have := predecessor_cases q; omega
        simp [eq]
      · have eq : y=8*b := by have := predecessor_cases q; omega
        simp [eq]
      · have heq : y=16*b := by have := predecessor_cases q; omega
        rw [heq]
        have := h.base
        grind
      · have := h.up _ hu q
        grind
    · intro y hu hy
      rcases List.mem_cons.mp hy with q|q
      · apply List.mem_cons.mpr
        have := predecessor_cases q
        exact .inl (by omega)
      · exact List.mem_cons_of_mem _ (h.up₂ y hu q)


private theorem Strip.boundary {N a n : Nat} {s f g : List Nat} (h : Strip N a n s f g) :
    CoversBoundary CoreNeighbor s (step a::step (step a)::(f++g)) := by
  intro x hx y he
  have hy := he.2.1
  rcases he.together.arc with e|e|e|e
  · rcases h.down _ hx with hh|hh
    · exact .inl (e ▸ hh)
    · exact .inr (by simp [← e,hh])
  · rcases h.up _ hy (e.symm ▸ hx) with hh|hh
    · exact .inl hh
    · exact .inr (by simp [hh])
  · rcases h.down _ hx with hh|hh
    · rcases h.down _ hh with h'|h'
      · exact .inl (e ▸ h')
      · exact .inr (by simp [← e,h'])
    · exact .inr (by simp [← e,hh])
  · rcases h.up _ (unit_step hy) (e.symm ▸ hx) with hh|hh
    · rcases h.up _ hy hh with h'|h'
      · exact .inl h'
      · exact .inr (by simp [h'])
    · exact .inr (by simp [h.up₂ _ hy hh])

private theorem initial_class (d : Nat) : ∃ r t : Nat, r%2=0 ∧ 13*r=16+3^d*t := by
  have e : 27^d%13=1 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  let t := 10*9^d
  have et : 3^d*t = 10*27^d := by
    unfold t
    rw [Nat.mul_left_comm,← Nat.mul_pow]
  refine ⟨(16+3^d*t)/13,t,?_⟩
  rw [et]
  omega

/-- For each n we get exactly 5n core vertices and at most 2n+5
outer neighbors. All vertices of the set can be required to belong
to any one rich piece above an arbitrary fixed cutoff. The boundary
is measured even in the full unit core, before applying that cutoff. -/
theorem Rich.core_strip {N x : Nat} (hx : Rich N x) (n : Nat) :
    ∃ s f : List Nat, s.Nodup ∧ s.length=5*n ∧ f.length=2*n+5 ∧
      (∀ y ∈ s, Tail N x y ∧ y%3≠0) ∧ CoversBoundary CoreNeighbor s f := by
  obtain ⟨r,t,hr,he⟩ := initial_class (n+2)
  have hm : 0<2*3^(n+2) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨M,H⟩ := hx.window 0 _ r 1 hm (by decide)
  obtain ⟨j,⟨hl,_⟩,hg⟩ := H (M+4*N+16) (by omega)
  let a := r+2*3^(n+2)*j
  have ha : 4*N+16<a := by unfold a; omega
  have h₁ : a%2=0 := by unfold a; rw [Nat.mul_assoc]; omega
  have h₂ : 13*a=16+3^(n+2)*(t+26*j) := by unfold a; grind
  obtain ⟨s,f,g,h⟩ := strip (N := N) n ha h₁ h₂
  refine ⟨s,_,h.distinct,h.size,?_,?_,h.boundary⟩
  · simp only [List.length_cons,List.length_append,h.side,h.side₂]; omega
  · intro y hy
    have gt : Tail N x a := hg 0 (by decide)
    exact ⟨gt.trans (h.inside y hy).1,(h.inside y hy).2.1⟩

/-- No rational constant strictly larger than 2/5 is valid, even
for all finite sets in a single specified component. -/
theorem core_optimal {x p q : Nat} (hx : 0<x) (hr : 2*q<5*p) :
    ∃ s f : List Nat, s.Nodup ∧ (∀ y ∈ s, Linked x y ∧ y%3≠0) ∧
      CoversBoundary CoreNeighbor s f ∧ q*f.length<p*s.length := by
  let n := 5*q+1
  obtain ⟨s,f,hn,hs,hf,hu,hc⟩ := (rich_zero hx).core_strip n
  refine ⟨s,f,hn,fun y hy => ⟨(hu y hy).1.linked,(hu y hy).2⟩,hc,?_⟩
  have h := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at h
  rw [hs,hf,Nat.mul_add,Nat.mul_comm q 5,Nat.mul_left_comm q 2 n,Nat.mul_left_comm p 5 n]
  rw [Nat.mul_assoc,Nat.mul_assoc] at h
  unfold n at *
  omega

end Collatz
