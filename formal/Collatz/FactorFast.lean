import Collatz.EulerPack

/-!
# Checking the factorial grid by a packed comparison

One base-`2^(m+1)` digit for each grid position, with its leading bit
reserved for the sign of the comparison.  All arithmetic is on natural
numbers.  The floor sequences are packed by the Euclidean algorithm.
-/

namespace Collatz.Barrier.Strong.Factor

open Nat Finset

namespace Fast

def pack (b h : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range h, f i * b^i

private theorem digit {b h i : ℕ} (hb : 0 < b) (hi : i < h)
    (f : ℕ → ℕ) (hf : ∀ j < h, f j < b) :
    pack b h f / b^i % b = f i := by
  induction i generalizing h f with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      rw [pack, sum_range_succ']
      simp only [pow_zero, mul_one, Nat.div_one, pow_succ, ← Nat.mul_assoc, ← sum_mul]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [pack, sum_range_succ']
      simp only [pow_zero, mul_one, pow_succ, ← Nat.mul_assoc, ← sum_mul]
      rw [Nat.mul_comm (b^i) b, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih (by omega) (fun j => f (j+1)) (fun j hj => hf _ (by omega))

private theorem top_bit {m h i : ℕ} (hi : i < h) (f : ℕ → ℕ)
    (hf : ∀ j < h, f j < 2^(m+1)) :
    (pack (2^(m+1)) h f).testBit ((m+1)*i + m) = true ↔ 2^m ≤ f i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add 2 ((m+1)*i) m, pow_mul 2 (m+1) i,
     ← Nat.div_div_eq_div_mul]
  have hd := digit (b := 2^(m+1)) (by positivity) hi f hf
  conv_lhs at hd => arg 2; rw [pow_succ]
  rw [Nat.mod_mul] at hd
  have hr := Nat.mod_lt (pack (2^(m+1)) h f / (2^(m+1))^i) (show 0 < 2^m by positivity)
  have ht := Nat.mod_lt (pack (2^(m+1)) h f / (2^(m+1))^i / 2^m) (by decide : 0 < 2)
  generalize h : (_ % 2) = z at hd ht ⊢
  rcases show z = 0 ∨ z = 1 by omega with hz | hz <;> rw [hz] at hd ⊢ <;> simp only [mul_zero, mul_one] at hd <;> omega

private theorem ones {b : ℕ} (hb : 1 < b) (h : ℕ) :
    (b^h-1)/(b-1) = ∑ i ∈ range h, b^i := by
  rw [← Euler.geom_eq (by omega : 0 < b), Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  rfl

def blocks (b h : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => Euler.packLow b h t + blocks b h ts

def highBlocks (b h : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => Euler.packHigh b h t + highBlocks b h ts

private theorem blocks_eq {b h : ℕ} (hb : 1 < b)
    (P : List ℕ) (hp : ∀ t ∈ P, 0 < t ∧ t ≤ h) :
    blocks b h P = pack b h (fun i => floors P i h) := by
  induction P with
  | nil => simp [blocks, pack, floors]
  | cons t ts ih =>
    obtain ⟨ht, hh⟩ := hp t (by simp)
    rw [blocks, Euler.packLow_eq hb ht hh, ih (fun j hj => hp j (by simp [hj]))]
    simp only [pack, floors, Euler.low, Nat.add_mul, sum_add_distrib, Nat.mul_comm t]

private theorem highBlocks_eq {b h : ℕ} (hb : 1 < b)
    (P : List ℕ) (hp : ∀ t ∈ P, 0 < t ∧ t ≤ h) :
    highBlocks b h P = pack b h (fun i => highFloors P i h) := by
  induction P with
  | nil => simp [highBlocks, pack, highFloors]
  | cons t ts ih =>
    obtain ⟨ht, hh⟩ := hp t (by simp)
    rw [highBlocks, Euler.packHigh_eq hb ht hh, ih (fun j hj => hp j (by simp [hj]))]
    simp only [pack, highFloors, Euler.high, Nat.add_mul, sum_add_distrib, Nat.mul_comm t]

private theorem highFloor_le (P : List ℕ) {i h : ℕ} (hi : i < h) :
    highFloors P i h ≤ P.sum := by
  induction P with
  | nil => simp [highFloors]
  | cons t ts ih =>
    rw [highFloors, List.sum_cons]
    apply Nat.add_le_add _ ih
    rw [Nat.mul_comm t]
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp
    exact (Euler.high_lt h hi).le

private theorem floor_le (P : List ℕ) {i h : ℕ} (hi : i < h) :
    floors P i h ≤ P.sum := by
  induction P with
  | nil => simp [floors]
  | cons t ts ih =>
    have hh : 0 < h := by omega
    rw [floors, List.sum_cons]
    exact Nat.add_le_add (by
      calc
        _ ≤ (t*h)/h := Nat.div_le_div_right (Nat.mul_le_mul_left t hi.le)
        _ = _ := Nat.mul_div_cancel t hh) ih

def packed (m H A : ℕ) (P Q : List ℕ) : Bool :=
  let b := 2^(m+1)
  let s := (b^H-1)/(b-1)
  let z := 2^m*s
  let x := H * highBlocks b H P
  let y := A*(s+Euler.packLow b H H) + H * blocks b H Q
  decide (((z+y-x) &&& z) = z)

private theorem mask {m h : ℕ} {x y : ℕ → ℕ}
    (hx : ∀ i < h, x i < 2^m) (hy : ∀ i < h, y i < 2^m) :
    let z := pack (2^(m+1)) h (fun _ => 2^m)
    ((z + pack (2^(m+1)) h y - pack (2^(m+1)) h x) &&& z) = z →
    ∀ i < h, x i ≤ y i := by
  let f := fun i => 2^m + y i - x i
  have hf (i : ℕ) (hi : i < h) : f i < 2^(m+1) := by
    have := hy i hi
    unfold f
    rw [pow_succ]
    omega
  intro z
  have eq : z + pack (2^(m+1)) h y - pack (2^(m+1)) h x = pack (2^(m+1)) h f := by
    apply Nat.sub_eq_of_eq_add
    unfold z pack
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← Nat.add_mul, ← Nat.add_mul, show f i + x i = 2^m + y i by
      unfold f
      have := hx i (mem_range.mp hi)
      omega]
  rw [eq]
  intro he i hi
  have hbit : z.testBit ((m+1)*i+m) = true :=
    (top_bit hi _ (by intro j _; exact Nat.pow_lt_pow_right (by decide) (by omega))).mpr le_rfl
  have hb := congrArg (fun a : ℕ => a.testBit ((m+1)*i+m)) he
  change ((_ : ℕ) &&& z).testBit ((m+1)*i+m) = _ at hb
  rw [Nat.testBit_and, hbit, Bool.and_true] at hb
  have := (top_bit hi f hf).mp hb
  unfold f at this
  have hp : 0 < (2:ℕ)^m := by positivity
  omega

theorem grid_of {H A m : ℕ} {P Q : List ℕ}
    (hH : 2*A < H) (hp : ∀ t ∈ P, 0 < t ∧ t ≤ H) (hq : ∀ t ∈ Q, 0 < t ∧ t ≤ H)
    (hm : H * (A+P.sum+Q.sum) < 2^m)
    (h : packed m H A P Q = true) : grid H A P Q H = true := by
  let b := 2^(m+1)
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  have hh : 0 < H := by omega
  let x := fun i => H * highFloors P i H
  let y := fun i => A*(1+i) + H * floors Q i H
  have hx (i : ℕ) (hi : i < H) : x i < 2^m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left H (le_trans (highFloor_le P hi) (by omega))) hm
  have hy (i : ℕ) (hi : i < H) : y i < 2^m := by
    apply lt_of_le_of_lt _ hm
    unfold y
    rw [Nat.mul_add H _ Q.sum, Nat.mul_add H A P.sum]
    exact Nat.add_le_add (le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right A (by omega))
      (Nat.le_add_right _ _)) (Nat.mul_le_mul_left H (floor_le Q hi))
  have hxy : ∀ i < H, x i ≤ y i := by
    refine mask hx hy ?_
    unfold packed at h
    dsimp only at h ⊢
    rw [decide_eq_true_eq, highBlocks_eq hb P hp, blocks_eq hb Q hq,
        Euler.packLow_eq hb hh le_rfl, ones hb] at h
    have he (i : ℕ) : Euler.low H H i = i := Nat.mul_div_cancel i hh
    simp only [x, y, pack, he, Nat.mul_add, Nat.add_mul, sum_add_distrib,
      Nat.mul_one, Finset.mul_sum, Nat.mul_assoc] at h ⊢
    exact h
  have ht (i : ℕ) (hi : i < H) : test H A P Q i := by
    have hv := hxy i hi
    unfold x y at hv
    let r := ((H-2*A)*(i+1)-1)/H
    have hr : H*r + 1 ≤ (H-2*A)*(i+1) := by
      have ht := Nat.mul_div_le ((H-2*A)*(i+1)-1) H
      have hm : 0 < (H-2*A)*(i+1) := Nat.mul_pos (by omega) (by omega)
      unfold r
      omega
    have hz : (H-2*A)*(i+1) + 2*(A*(1+i)) = H*(i+1) := by
      rw [Nat.sub_mul, ← Nat.mul_assoc, Nat.add_comm 1 i]
      exact Nat.sub_add_cancel (Nat.mul_le_mul_right (i+1) hH.le)
    have ht : 2*highFloors P i H + r ≤ 2*floors Q i H + i := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := H)
      rw [Nat.mul_succ]
      simp only [Nat.mul_add, Nat.mul_left_comm H 2] at hv hz hr ⊢
      omega
    unfold test
    exact le_trans (show highFloors P i H ≤ floors Q i H + (i-r)/2 by omega)
      (Nat.add_le_add_left (le_max_right _ _) _)
  suffices ∀ j ≤ H, grid H A P Q j = true from this H le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [grid, Bool.and_eq_true]
    exact ⟨decide_eq_true (ht j (by omega)), ih (by omega)⟩

end Fast
end Collatz.Barrier.Strong.Factor
