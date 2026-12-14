import Collatz.TriplePotential
import Collatz.TripleResidues

/-!
# Tracking the middle lane for a few more bits

As long as no pair of counts ties, the order of the three lanes
is preserved. This lets the six-digit parity test apply without
assuming that the offsets use the same orientation at a tie.
-/
namespace Collatz

inductive Arrangement (u : Trio) : Lane → Lane → Lane → Prop
  | xyz : Arrangement u u.x u.y u.z
  | zyx : Arrangement u u.z u.y u.x
  | yzx : Arrangement u u.y u.z u.x
  | xzy : Arrangement u u.x u.z u.y
  | zxy : Arrangement u u.z u.x u.y
  | yxz : Arrangement u u.y u.x u.z

theorem Arrangement.next {u : Trio} {x y z : Lane} (h : Arrangement u x y z) (e : Nat) :
    Arrangement (u.next e) (x.next e) (y.next e) (z.next e) := by
  cases h
  · exact .xyz
  · exact .zyx
  · exact .yzx
  · exact .xzy
  · exact .zxy
  · exact .yxz

theorem Arrangement.width {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hp : x.q≤y.q) (hq : y.q≤z.q) : u.width+2*x.q=2*z.q := by
  have := u.xy.gap
  have := u.yz.gap
  have := u.zx.gap
  unfold Trio.width Trio.sum
  cases h <;> omega

theorem Arrangement.strict {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hn : ¬u.Near) (hp : x.q≤y.q) (hq : y.q≤z.q) : x.q<y.q ∧ y.q<z.q := by
  have := u.xy.gap
  have := u.yz.gap
  have := u.zx.gap
  unfold Trio.Near at hn
  cases h <;> omega

theorem Arrangement.same {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hm : u.moves=0) (i : Nat) : x.bit i=y.bit i ∧ z.bit i=y.bit i := by
  have h₁ : u.a.move=0 ∧ u.b.move=0 ∧ u.c.move=0 := by unfold Trio.moves Trio.sum at hm; omega
  simp [u.xy.move i,u.yz.move i,u.zx.move i,ite_eq_left_iff] at h₁
  cases h <;> omega

theorem Lane.bit_index (x : Lane) (i : Nat) : x.bit i=(x.bit 0 + i)%2 := by
  obtain ⟨a,m,hm,he⟩ := x.stride
  unfold bit
  rw [he,he 0,Nat.mul_zero,Nat.add_zero,Nat.add_mod a,Nat.mul_mod,hm,Nat.one_mul]
  omega

theorem Lane.order {x y : Lane} (h : x.q<y.q) (e : Nat) : (x.next e).q≤(y.next e).q := by
  simp only [next,bit]
  omega

theorem Lane.continue (x : Lane) (i t : Nat) :
    digitEnd (t+1) (x.f i) = digitEnd t ((x.next (i%2)).f (i/2)) := by
  induction t with
  | zero =>
    simp only [digitEnd,next]
    rw [Nat.div_add_mod]
  | succ t ih => rw [digitEnd,ih]; rfl

theorem Arrangement.first {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hp : x.q<y.q) (hq : y.q<z.q) (hs : ¬u.Middle) (i : Nat) :
    x.bit i=y.bit i ∨ z.bit i=y.bit i := by
  apply Classical.byContradiction
  intro no
  apply hs
  refine ⟨u.moves_eq.resolve_left (fun hm => no (.inl (h.same hm i).1)),?_⟩
  have h₁ := h.width (Nat.le_of_lt hp) (Nat.le_of_lt hq)
  have h₂ := (h.next 0).width (Lane.order hp 0) (Lane.order hq 0)
  have hx : x.bit i=z.bit i := by unfold Lane.bit at *; omega
  rw [Lane.bit_index _ i,Lane.bit_index _ i] at hx
  simp only [Lane.next,Lane.bit] at h₂
  unfold Lane.bit at hx
  omega

def Trio.Silent : Nat → Trio → Prop
  | 0, _ => True
  | k+1, u => ¬u.Alarm ∧ (u.next 0).Silent k ∧ (u.next 1).Silent k

theorem Arrangement.bits {k : Nat} {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hp : x.q≤y.q) (hq : y.q≤z.q) (hs : u.Silent k) (i t : Nat) (ht : t<k) :
    digitEnd t (x.f i)%2=digitEnd t (y.f i)%2 ∨
      digitEnd t (z.f i)%2=digitEnd t (y.f i)%2 := by
  induction k generalizing u x y z i t with
  | zero => omega
  | succ k ih =>
    rw [Trio.Silent] at hs
    obtain ⟨h₁,h₂⟩ := h.strict (fun he => hs.1 (.inl he)) hp hq
    cases t with
    | zero => exact h.first h₁ h₂ (fun he => hs.1 (.inr he)) i
    | succ t =>
      have h' : (u.next (i%2)).Silent k := by
        rcases Nat.mod_two_eq_zero_or_one i with e|e
        · rw [e]; exact hs.2.1
        · rw [e]; exact hs.2.2
      rw [x.continue i t,y.continue i t,z.continue i t]
      exact ih (h.next _) (Lane.order h₁ _) (Lane.order h₂ _) h' _ _ (by omega)


theorem Arrangement.moving {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hm : u.moves=2) : x.bit 0≠y.bit 0 ∨ z.bit 0≠y.bit 0 := by
  have h₁ : ¬ (u.x.bit 0=u.y.bit 0 ∧ u.y.bit 0=u.z.bit 0) := by
    rintro ⟨h₁,h₂⟩
    simp [Trio.moves,Trio.sum,u.xy.move 0,u.yz.move 0,u.zx.move 0,h₁,h₂] at hm
  cases h <;> omega

theorem Arrangement.deep {u : Trio} {x y z : Lane} (h : Arrangement u x y z)
    (hp : x.q≤y.q) (hq : y.q≤z.q) (hs : u.Silent 6) (hm : u.moves=2)
    {a b : Offset} (ha : Paired a x y) (hb : Paired b z y) : a.Deep ∨ b.Deep := by
  have hq' : NoMiddleBits x y z := h.bits hp hq hs
  rcases h.moving hm with he|he
  · exact .inr (hq'.deep ha hb he)
  · have hq'' : NoMiddleBits z y x := fun i t ht => Or.symm (hq' i t ht)
    exact .inl (hq''.deep hb ha he)

/-- If some gap moves now but no continuation of at most six
bits pays through area or closeness, one pair is congruent as
an affine function modulo 32. -/
theorem Trio.silent_deep {u : Trio} (hs : u.Silent 6) (hm : u.moves=2) :
    u.a.Deep ∨ u.b.Deep ∨ u.c.Deep := by
  have h : u.x.q≤u.y.q ∧ u.y.q≤u.z.q ∨ u.z.q≤u.y.q ∧ u.y.q≤u.x.q ∨
      u.y.q≤u.z.q ∧ u.z.q≤u.x.q ∨ u.x.q≤u.z.q ∧ u.z.q≤u.y.q ∨
      u.z.q≤u.x.q ∧ u.x.q≤u.y.q ∨ u.y.q≤u.x.q ∧ u.x.q≤u.z.q := by omega
  rcases h with h|h|h|h|h|h
  · have := Arrangement.xyz.deep h.1 h.2 hs hm u.xy u.yz.symm; grind only
  · have := Arrangement.zyx.deep h.1 h.2 hs hm u.yz.symm u.xy; grind only
  · have := Arrangement.yzx.deep h.1 h.2 hs hm u.yz u.zx.symm; grind only
  · have := Arrangement.xzy.deep h.1 h.2 hs hm u.zx.symm u.yz; grind only
  · have := Arrangement.zxy.deep h.1 h.2 hs hm u.zx u.xy.symm; grind only
  · have := Arrangement.yxz.deep h.1 h.2 hs hm u.xy.symm u.zx; grind only

end Collatz
