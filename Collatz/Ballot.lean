import Collatz.Counting
import Collatz.Rotation

/-!
Pascal's recursion on the free parity wires, followed by a cyclic ballot
bound on the layer with s ones. Each word has at least one good rotation.
-/
namespace Collatz
noncomputable section

def binom (k s : Nat) := count (2^k) (fun w => ones w k = s)

theorem binom_base (s : Nat) : binom 0 s = if s = 0 then 1 else 0 := by
  cases s <;> simp [binom, count, total, flag, ones]

theorem read_zero {r k : Nat} (h : r < 2^k) : ones r (k+1) = ones r k := by
  simp [ones, bit, Nat.div_eq_of_lt h]

theorem read_one {r k : Nat} (h : r < 2^k) : ones (2^k+r) (k+1) = ones r k+1 := by
  rw [show 2^k+r=r+2^k*1 by omega, ones, ones_lift h _ (Nat.le_refl _)]
  rw [bit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt h]

theorem binom_split (k s : Nat) :
    binom (k+1) s = binom k s + count (2^k) (fun r => ones r k+1 = s) := by
  unfold binom count
  rw [Nat.two_pow_succ, total_split]
  congr 1
  · apply total_congr
    intro r hr
    simp only [read_zero hr]
  · apply total_congr
    intro r hr
    simp only [read_one hr]

theorem binom_zero (k : Nat) : binom k 0 = 1 := by
  induction k with
  | zero => simp [binom_base]
  | succ k ih =>
    rw [binom_split, ih, count_empty (by intro r _; omega), Nat.add_zero]

theorem binom_pascal (k s : Nat) : binom (k+1) (s+1) = binom k (s+1) + binom k s := by
  rw [binom_split]
  simp [binom]

def Good (k s w : Nat) : Prop := SafeWord w k ∧ ones w k = s

def layer (k s : Nat) := count (2^k) (Good k s)

theorem ballot_count {k s : Nat} (hk : 0 < k) (h : 2^k ≤ 3^s) :
    binom k s ≤ k * layer k s := by
  let good (a w : Nat) := Good k s (rotate w k a)
  have g : binom k s ≤ total (fun a => count (2^k) (good a)) k := by
    apply count_cover
    intro w hw he
    obtain ⟨a,ha,rot⟩ := ballot_rotation hk hw (by rwa [he])
    exact ⟨a, ha, rot, (rotate_count hw (Nat.le_of_lt ha)).trans he⟩
  rw [Nat.mul_comm, ← total_const]
  apply Nat.le_trans g
  apply total_le
  intro a ha
  have e := Nat.le_of_lt ha
  exact count_injection (fun w => rotate w k a) (fun _ hw t => ⟨rotate_lt hw e, t⟩)
    fun i hi j hj _ _ => rotate_distinct e i hi j hj

end
end Collatz
