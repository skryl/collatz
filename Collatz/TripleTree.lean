import Collatz.PairCount
import Collatz.VisitSwing

/-!
# Three affine labels driven by the same binary input

A lane records its current value as a function of the remaining
input and the accumulated number of odd shortcut steps. The three
pair offsets carry their own orientation at ties. No independence
between the three pairs is used.
-/
namespace Collatz

structure Lane where
  f : Nat → Nat
  q : Nat
  stride : OddStride f

def Lane.bit (x : Lane) (i : Nat) := x.f i%2

def Lane.next (x : Lane) (e : Nat) : Lane :=
  ⟨_,x.q+x.bit e,x.stride.read e⟩

def Ahead (s : Offset) (x y : Lane) : Prop :=
  y.q=x.q+s.gap ∧ ∀ i, s.relates (x.f i) (y.f i)

def Paired (s : Offset) (x y : Lane) : Prop := Ahead s x y ∨ Ahead s y x

theorem Paired.symm {s : Offset} {x y : Lane} (h : Paired s x y) : Paired s y x := Or.symm h

theorem Paired.order {s : Offset} {x y : Lane} (h : Paired s x y) (hxy : x.q<y.q) :
    Ahead s x y := h.resolve_right (fun e => by have := e.1; omega)

theorem Paired.gap {s : Offset} {x y : Lane} (h : Paired s x y) :
    y.q=x.q+s.gap ∨ x.q=y.q+s.gap := h.imp (fun e => e.1) (fun e => e.1)

theorem Paired.parity {s : Offset} {x y : Lane} (h : Paired s x y) (i : Nat) :
    s.delta%2=0 ↔ x.bit i=y.bit i := by
  unfold Lane.bit
  rcases h with h|h <;> have := Offset.parities (h.2 i) <;> omega

theorem Paired.merged {x y : Lane} (h : Paired merged x y) (i : Nat) :
    x.q=y.q ∧ x.f i=y.f i := by
  rcases h with h|h <;> obtain ⟨hq,hr⟩ := h <;> specialize hr i <;>
    simp [Offset.relates,Collatz.merged] at hq hr <;> omega

theorem Ahead.read {s : Offset} {x y : Lane} (h : Ahead s x y) (e : Nat) :
    Paired (s.child (x.bit e)) (x.next e) (y.next e) := by
  have hr (i : Nat) := (s.advance (h.2 (2*i+e)) (x.stride.parity e i) 0).1
  have hp := Offset.parities (h.2 e)
  have hq := h.1
  by_cases ht : s.turn (x.bit e)
  · right
    refine ⟨?_,fun i => ?_⟩
    · unfold Offset.turn Lane.bit at ht
      simp [Lane.next,Lane.bit,Offset.child,Offset.right,ht.1,ht.2.1,ht.2.2]
      omega
    · unfold Lane.bit at ht
      simpa only [Lane.next,Lane.bit,Offset.first,Offset.second,ite_eq_left ht] using hr i
  · left
    refine ⟨?_,fun i => ?_⟩
    · unfold Offset.turn Lane.bit at ht
      by_cases hx : x.f e%2=0 <;> by_cases hc : s.delta%2=0 <;>
        by_cases hk : s.gap=0 <;>
        simp [Lane.next,Lane.bit,Offset.child,Offset.left,Offset.right,hx,hc,hk] <;> omega
    · unfold Lane.bit at ht
      simpa only [Lane.next,Lane.bit,Offset.first,Offset.second,ite_eq_right ht] using hr i

/-- Each pair sees both of its children, in some order. -/
def SplitPair (s l r : Offset) : Prop :=
  l=s.left ∧ r=s.right ∨ l=s.right ∧ r=s.left

theorem SplitPair.add {s l r : Offset} (h : SplitPair s l r) (f : Offset → Nat) :
    f l + f r = f s.left + f s.right := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Nat.add_comm _ _

theorem SplitPair.absorbed {l r : Offset} (h : SplitPair merged l r) :
    l=merged ∧ r=merged := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem SplitPair.step {s l r : Offset} (h : SplitPair s l r) :
    l.gap≤s.gap+1 ∧ r.gap≤s.gap+1 := by
  have := s.gap_step
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

noncomputable def Paired.read {s : Offset} {x y : Lane} (_ : Paired s x y) (e : Nat) : Offset :=
  open scoped Classical in
  if Ahead s x y then s.child (x.bit e) else s.child (y.bit e)

theorem Paired.next {s : Offset} {x y : Lane} (h : Paired s x y) (e : Nat) :
    Paired (h.read e) (x.next e) (y.next e) := by
  unfold read
  split
  · rename_i he; exact he.read e
  · rename_i he; exact ((h.resolve_left he).read e).symm

theorem Paired.split {s : Offset} {x y : Lane} (h : Paired s x y) :
    SplitPair s (h.read 0) (h.read 1) := by
  have he (u : Lane) : SplitPair s (s.child (u.bit 0)) (s.child (u.bit 1)) := by
    have := u.stride.flip
    unfold Offset.child Lane.bit
    split <;> split <;> first | omega | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  unfold read
  split <;> exact he _

structure Trio where
  x : Lane
  y : Lane
  z : Lane
  a : Offset
  b : Offset
  c : Offset
  xy : Paired a x y
  yz : Paired b y z
  zx : Paired c z x

noncomputable def Trio.next (u : Trio) (e : Nat) : Trio :=
  ⟨_,_,_,_,_,_,u.xy.next e,u.yz.next e,u.zx.next e⟩

theorem Trio.split (u : Trio) :
    SplitPair u.a (u.next 0).a (u.next 1).a ∧
    SplitPair u.b (u.next 0).b (u.next 1).b ∧
    SplitPair u.c (u.next 0).c (u.next 1).c := ⟨u.xy.split,u.yz.split,u.zx.split⟩

def Trio.Live (u : Trio) : Prop := u.a≠merged ∧ u.b≠merged ∧ u.c≠merged

theorem Trio.live_parent (u : Trio) {e : Nat} (he : e=0 ∨ e=1)
    (h : (u.next e).Live) : u.Live := by
  obtain ⟨ha,hb,hc⟩ := u.split
  refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
  · rw [a] at ha
    rcases he with rfl|rfl
    · exact h.1 ha.absorbed.1
    · exact h.1 ha.absorbed.2
  · rw [b] at hb
    rcases he with rfl|rfl
    · exact h.2.1 hb.absorbed.1
    · exact h.2.1 hb.absorbed.2
  · rw [c] at hc
    rcases he with rfl|rfl
    · exact h.2.2 hc.absorbed.1
    · exact h.2.2 hc.absorbed.2

def Trio.Below (u : Trio) (H : Nat) : Prop := u.a.gap<H ∧ u.b.gap<H ∧ u.c.gap<H

theorem Trio.below_next (u : Trio) {H : Nat} (h : u.Below H) :
    (u.next 0).Below (H+1) ∧ (u.next 1).Below (H+1) := by
  have := u.split.1.step
  have := u.split.2.1.step
  have := u.split.2.2.step
  unfold Below at *
  omega

def Trio.sum (u : Trio) (f : Offset → Nat) := f u.a + f u.b + f u.c

theorem Trio.sum_next (u : Trio) (f : Offset → Nat) :
    (u.next 0).sum f + (u.next 1).sum f =
      u.sum (fun s => f s.left + f s.right) := by
  have := u.split.1.add f
  have := u.split.2.1.add f
  have := u.split.2.2.add f
  simp only [sum]
  omega

end Collatz
