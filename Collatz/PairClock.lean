import Collatz.Waiting

/-!
# One binary digit and the ordinary Collatz clock

Reading a bit uses one or two ordinary arrows of the same three-node
hypergraph. If the first label has k fewer odd steps, give it k more
ordinary steps in the test for future agreement.
-/
namespace Collatz

def short (x : Nat) : Nat := if x%2=0 then x/2 else (3*x+1)/2

theorem short_even {x : Nat} (hx : x%2=0) :
    2*(short x : Int)=x ∧ steps 1 x=short x := by
  simp [short,step,steps,hx]
  omega

theorem short_odd {x : Nat} (hx : x%2≠0) :
    2*(short x : Int)=3*(x:Int)+1 ∧ steps 2 x=short x := by
  rw [show x=2*(x/2)+1 by omega,steps_odd]
  unfold short
  split <;> omega

def Offset.relates (s : Offset) (x y : Nat) : Prop :=
  (y:Int)=3^s.gap*x+s.delta

def Offset.agrees (s : Offset) (t x y : Nat) : Prop :=
  steps (2*t+s.gap) x = steps (2*t) y

def Offset.child (s : Offset) (b : Nat) := if b=0 then s.left else s.right

def Offset.turn (s : Offset) (b : Nat) : Prop := b≠0 ∧ s.delta%2≠0 ∧ s.gap=0

instance turnDecidable (s : Offset) (b : Nat) : Decidable (s.turn b) := by
  unfold Offset.turn
  infer_instance

def Offset.first (s : Offset) (b x y : Nat) := if s.turn b then short y else short x

def Offset.second (s : Offset) (b x y : Nat) := if s.turn b then short x else short y

theorem Offset.parities {s : Offset} {x y : Nat} (h : s.relates x y) :
    y%2 = (x + s.delta : Int)%2 := by
  have hpow : (3:Int)^s.gap%2=1 := by
    rw [show (3:Int)^s.gap=((3^s.gap : Nat):Int) by simp]
    have := three_odd s.gap
    omega
  unfold relates at h
  have g := congrArg (fun z => z%2) h
  change (y:Int)%2=(3^s.gap*x+s.delta)%2 at g
  rw [Int.add_emod,Int.mul_emod,hpow,Int.one_mul] at g
  omega

private theorem divide_shift {x y z : Int} (h : 2*x=2*y+z) : x=y+z/2 := by omega

private theorem extend_both {x y i j a b : Nat} (e : steps i x=short x)
    (f : steps j y=short y) (n : Nat) (g : steps a (short x)=steps b (short y)) :
    steps (i+a+n) x = steps (j+b+n) y := by
  rw [steps_add,steps_add (j+b),steps_add i a x,steps_add j b y,e,f,g]

theorem Offset.advance (s : Offset) {x y : Nat} (h : s.relates x y)
    {b : Nat} (hb : x%2=b) (t : Nat) :
    (s.child b).relates (s.first b x y) (s.second b x y) ∧
    ((s.child b).agrees t (s.first b x y) (s.second b x y) → s.agrees (t+1) x y) := by
  have hp := Offset.parities h
  unfold relates at h
  by_cases hx : x%2=0
  · obtain ⟨ex,fx⟩ := short_even hx
    have hb' : b=0 := by omega
    by_cases hc : s.delta%2=0
    · obtain ⟨ey,fy⟩ := short_even (by omega : y%2=0)
      simp only [child,hb',ite_true,left,hc,first,second,turn,ne_eq,not_true_eq_false,
        false_and,ite_false,relates,agrees]
      constructor
      · grind
      · intro g
        have hg := extend_both fx fy 1 g
        grind
    · obtain ⟨ey,fy⟩ := short_odd (by omega : y%2≠0)
      simp [child,hb',left,hc,first,second,turn,relates,agrees]
      constructor
      · rw [Int.pow_succ]
        apply divide_shift
        have := congrArg (fun z : Int => 3^s.gap*z) ex
        grind
      · intro g
        have hg := extend_both fx fy 0 g
        grind
  · obtain ⟨ex,fx⟩ := short_odd hx
    have hb' : b≠0 := by omega
    by_cases hc : s.delta%2=0
    · obtain ⟨ey,fy⟩ := short_odd (by omega : y%2≠0)
      simp [child,hb',right,hc,first,second,turn,relates,agrees]
      constructor
      · apply divide_shift
        have := congrArg (fun z : Int => 3^s.gap*z) ex
        grind
      · intro g
        have hg := extend_both fx fy 0 g
        grind
    · obtain ⟨ey,fy⟩ := short_even (by omega : y%2=0)
      by_cases hk : s.gap=0
      · simp [child,hb',right,hc,hk,first,second,turn,relates,agrees]
        constructor
        · rw [hk,Int.pow_zero] at h
          grind
        · intro g
          have hg := extend_both fx fy 0 g.symm
          grind
      · simp [child,hb',right,hc,hk,first,second,turn,relates,agrees]
        constructor
        · rw [show (3:Int)^s.gap=3^(s.gap-1)*3 by
            rw [← Int.pow_succ,show (s.gap-1).succ=s.gap by omega]] at h
          apply divide_shift
          have := congrArg (fun z : Int => 3^(s.gap-1)*z) ex
          grind
        · intro g
          have hg := extend_both fx fy 1 g
          grind

end Collatz
