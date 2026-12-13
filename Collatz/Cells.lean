import Collatz.Boundary

/-!
A local tensor has binary wires d,p and ternary wires a,h. The nonzero
entries satisfy 3d+a = 2h+p. We store a deterministic tensor by returning
the only output pair with entry 1. The recursive contraction follows the
unique nonzero term at each cell.
-/
namespace Collatz

def cell (d a : Nat) : Nat × Nat := ((3*d+a)%2, (3*d+a)/2)

theorem cell_shape {d a : Nat} (hd : d < 2) (ha : a < 3) :
    (cell d a).1 < 2 ∧ (cell d a).2 < 3 := by
  simp only [cell]; omega

theorem cell_iff {d a p h : Nat} (hp : p < 2) :
    cell d a = (p,h) ↔ 3*d+a = 2*h+p := by
  simp only [cell, Prod.mk.injEq]; omega

theorem cell_inverse {d a p h : Nat} (ha : a < 3) (hp : p < 2) :
    cell d a = (p,h) ↔ d = (2*h+p)/3 ∧ a = (2*h+p)%3 := by
  rw [cell_iff hp]; omega

/-- The crossing is also a permutation when both ternary wires are on
    opposite sides of a cut and the two bit wires exchange roles. -/
theorem cell_sideways {a p : Nat} (ha : a < 3) (hp : p < 2) :
    ∃ d h : Nat, d < 2 ∧ h < 3 ∧ cell d a = (p,h) ∧
      ∀ u v, u < 2 → cell u a = (p,v) → u = d ∧ v = h := by
  refine ⟨(p+a)%2, (3*((p+a)%2)+a)/2, by omega, by omega, ?_, ?_⟩
  · rw [cell_iff hp]; omega
  · intro u v hu he
    rw [cell_iff hp] at he
    have eu : u = (p+a)%2 := by omega
    exact ⟨eu, by rw [← eu]; omega⟩

/-- Cross the incoming bit d with s ternary digits of b, high digit first.
    The result consists of one parity bit and s new ternary digits. -/
def cross : Nat → Nat → Nat → Nat × Nat
  | 0, _, d => (d,0)
  | s+1, b, d =>
    let (x,y) := cross s (b/3) d
    let (p,h) := cell x (b%3)
    (p, 3*y+h)

theorem cross_value (s b d : Nat) (hb : b < 3^s) (hd : d < 2) :
    cross s b d = ((b+3^s*d)%2, (b+3^s*d)/2) := by
  induction s generalizing b with
  | zero =>
    simp only [Nat.pow_zero] at hb
    simp only [cross, Nat.pow_zero, Nat.one_mul, Prod.mk.injEq]; omega
  | succ s ih =>
    have e : b/3 < 3^s := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      (by rwa [Nat.pow_succ] at hb)
    rw [cross, ih _ e, Nat.pow_succ, Nat.mul_right_comm (3^s) 3 d]
    simp only [cell, Prod.mk.injEq]
    omega

theorem cross_shape (s b d : Nat) (hb : b < 3^s) (hd : d < 2) :
    (cross s b d).1 < 2 ∧ (cross s b d).2 < 3^s := by
  rw [cross_value s b d hb hd]
  have := Nat.mul_le_mul_left (3^s) (show d ≤ 1 by omega)
  simp only
  omega

/-- If p=1 the new low ternary digit is 2. -/
def append (p h : Nat) := if p = 0 then h else 3*h+2

theorem append_step (x : Nat) : append (x%2) (x/2) = step x := by
  unfold append step
  split <;> omega

/-- Open labels (parity code, number of ternary wires, ternary carry).
    No orbit function is used in this contraction. -/
def scan (n : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0,0,0)
  | k+1 =>
    let (w,s,b) := scan n k
    let (p,h) := cross s b (n/2^k%2)
    (w + 2^k*p, s+p, append p h)

theorem scan_exact (n k : Nat) :
    scan n k = (code n k, odds n k, orbit (n%2^k) k) := by
  induction k with
  | zero => simp [scan, code, odds, orbit, run, Nat.mod_one]
  | succ k ih =>
    let r := n%2^k
    let d := n/2^k%2
    have e : r < 2^k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hd : d < 2 := by unfold d; omega
    obtain ⟨cw, sw, ow⟩ := split_boundary n k
    have ca : orbit r k < 3^(odds n k) := by rw [sw]; exact carry_lt e
    have val : orbit (n%2^(k+1)) k = orbit r k + 3^(odds n k)*d := by
      rw [sw, Nat.mod_pow_succ, (lift _ _ _).2.2]
    have par : (orbit r k + 3^(odds n k)*d)%2 = orbit n k%2 := by
      rw [ow, Nat.add_mod, Nat.add_mod (orbit _ k) (3^_*(n/2^k)) 2,
        Nat.mul_mod, Nat.mul_mod (3^_) (n/2^k) 2, odd_pow]
      simp [d,r]
    simp only [scan, ih]
    rw [cross_value _ _ _ ca hd]
    change (_, _, append _ _) = (_, _, step (orbit (n%2^(k+1)) k))
    rw [append_step, ← val, val, par, code, odds]

/-- Attach the untouched high bits to recover the actual output. -/
def output (n k : Nat) : Nat :=
  let (_,s,b) := scan n k
  b + 3^s*(n/2^k)

theorem output_exact (n k : Nat) : output n k = orbit n k := by
  simp only [output, scan_exact]
  exact (split_boundary n k).2.2.symm

end Collatz
