import Collatz.StrongTall
import Collatz.TraceTranslated
import Collatz.BarrierAbsorb

/-!
# One descent for a translated endpoint image with the odd count retained

At any failure of the slope test the homogeneous part maps the interval
into length at most 2^(k-G). An absolute bound for the additive term
costs at most that much again, independently of the translate. We can
then apply a uniform image estimate at the smaller rank. Keeping the
failure date and its count allows exact continuation to the given time.
-/

namespace Collatz.Barrier.Strong

open Finset Function Trace
open scoped Classical

private theorem count_le (i n : ℕ) : oddInputs i n ≤ i := by
  induction i generalizing n with
  | zero => simp [oddInputs]
  | succ i ih => rw [oddInputs]; specialize ih (shortcut n); omega

private theorem offset_lt (i n : ℕ) : offset i n < 3^i := by
  induction i generalizing n with
  | zero => simp [offset, oddInputs]
  | succ i ih =>
    have h : 2 * shortcut n = 3^(n%2) * n + n%2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [shortcut, h] <;> omega
    have he : offset (i+1) n =
        3^oddInputs i (shortcut n) * (n%2) + 2*offset i (shortcut n) := by
      apply Nat.add_left_cancel (n := 3^oddInputs (i+1) n * n)
      rw [offset_eq, iterate_succ_apply, oddInputs, pow_add, pow_succ]
      linear_combination 3^oddInputs i (shortcut n) * h - 2 * offset_eq i (shortcut n)
    rw [he, pow_succ]
    have h₁ : 3^oddInputs i (shortcut n) * (n%2) ≤ 3^i :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (count_le i (shortcut n)))
        (show n % 2 ≤ 1 by omega)).trans (by simp)
    specialize ih (shortcut n)
    omega

def HighUntil (L D n : ℕ) : Prop :=
  ∀ i ≤ L, 2^i ≤ 3^oddInputs i n * 2^D

private theorem offset_cost {i k D L : ℕ} (hk : 2*L ≤ 3*(k-D)) (hi : i ≤ L) :
    3^i ≤ 2^(i+(k-D)) := by
  apply (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm i 3, pow_mul]
  calc
    _ ≤ (2^5)^i := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

private def start (s i q : ℕ) := (3^q*s+2^i-1)/2^i

private theorem locate {i s k D L n : ℕ} (hk : 2*L ≤ 3*(k-D)) (hd₀ : D ≤ k) (hi : i ≤ L)
    (hn : n ∈ Ico s (s+2^k)) (hf : 3^oddInputs i n * 2^(D) < 2^i) :
    shortcut^[i] n ∈ Ico (start s i (oddInputs i n))
      (start s i (oddInputs i n) + 2^(k-D+1)) := by
  let q := oddInputs i n
  let r := k-D
  have hz := Nat.two_pow_pos i
  have ho : offset i n < 2^i * 2^r := by
    rw [← pow_add]
    exact (offset_lt _ _).trans_le (offset_cost hk hi)
  have hp : 3^q * 2^k ≤ 2^i * 2^r := by
    have hd := Nat.mul_le_mul_right (2^r) hf.le
    rw [mul_assoc, ← pow_add, show D+r=k by unfold r; omega] at hd
    exact hd
  have hm := Nat.mod_lt (3^q*s+2^i-1) hz
  have he := Nat.mod_add_div (3^q*s+2^i-1) (2^i)
  change (3^q*s+2^i-1) % 2^i + 2^i * start s i q = _ at he
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  refine mem_Ico.mpr ⟨?_,?_⟩
  · have ha : 3^q*s ≤ 2^i * shortcut^[i] n :=
      (Nat.mul_le_mul_left _ hl).trans (Digit.homogeneous_le i n)
    have hb : 2^i * start s i q < 2^i * (shortcut^[i] n + 1) := by
      rw [mul_add,mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hb)
  · change shortcut^[i] n < start s i q + 2^(r+1)
    apply Nat.lt_of_mul_lt_mul_left
    rw [← offset_eq i n, mul_add, pow_succ]
    have hd := Nat.mul_lt_mul_of_pos_left hu (show 0 < 3^q by positivity)
    rw [mul_add] at hd
    have ha : 3^q*s ≤ 2^i * start s i q := by omega
    change 3^q*n + offset i n < _
    rw [← mul_assoc (2^i)]
    omega


/-- One translated descent to rank k - D + 1, with the cost
of recording the date and the count charged only on descending starts. -/
theorem image_step_flex {k D L s t : ℕ} (hk : 2*L ≤ 3*(k-D)) (hd₀ : D ≤ k) (ht : L ≤ t)
    {M : ℝ} (hM : ∀ v u : ℕ, t ≤ v + (L) →
      ((jointImage v u (k-D+1)).card:ℝ) ≤ M) :
    ((jointImage t s k).card : ℝ) ≤
      (((Ico s (s+2^k)).filter (HighUntil L D)).card:ℝ) + ((L+1:ℕ):ℝ)^2*M := by
  let A := (Ico s (s+2^k)).filter (HighUntil L D)
  let H := A.image fun n => (shortcut^[t] n, oddInputs t n)
  let indices := range (L+1) ×ˢ range (L+1)
  let B (i : ℕ × ℕ) :=
    (jointImage (t-i.1) (start s i.1 i.2) (k-D+1)).image
      fun p => (p.1, i.2+p.2)
  have hsub : jointImage t s k ⊆ H ∪ indices.biUnion B := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    by_cases h : HighUntil L D n
    · exact mem_union_left _ (mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,h⟩,rfl⟩)
    unfold HighUntil at h
    push Not at h
    obtain ⟨i,hi,hf⟩ := h
    have him : (i,oddInputs i n) ∈ indices := mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
       mem_range.mpr (Nat.lt_succ_of_le ((count_le i n).trans hi))⟩
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨_, him, mem_image.mpr ⟨(shortcut^[t-i] (shortcut^[i] n),
      oddInputs (t-i) (shortcut^[i] n)),mem_image.mpr ⟨_,locate hk hd₀ hi hn hf,rfl⟩,?_⟩⟩
    have hs : i ≤ t := hi.trans ht
    exact Prod.ext
      (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hs])
      (by dsimp; rw [← oddInputs_add_steps, Nat.add_sub_of_le hs])
  have hb (i : ℕ × ℕ) (hi : i ∈ indices) : ((B i).card:ℝ) ≤ M := by
    have hi' := mem_range.mp (mem_product.mp hi).1
    have ht' : t ≤ (t-i.1) + (L) := by omega
    exact (Nat.cast_le.mpr card_image_le).trans (hM _ _ ht')
  have hw : (jointImage t s k).card ≤ A.card + ∑ i ∈ indices, (B i).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_biUnion_le))
  apply (Nat.cast_le (α := ℝ) |>.mpr hw).trans
  rw [Nat.cast_add, Nat.cast_sum]
  apply add_le_add le_rfl
  apply (sum_le_sum hb).trans_eq
  rw [sum_const, nsmul_eq_mul, sq]
  simp only [indices, card_product, card_range, Nat.cast_mul]

/-- Specialization to the earlier fixed level. -/
theorem image_step {k m s t : ℕ} (hk : 14000*m ≤ k) (ht : k+1000*m ≤ t)
    {M : ℝ} (hM : ∀ v u : ℕ, t ≤ v + (k+1000*m) →
      ((jointImage v u (k-6*m/5+1)).card:ℝ) ≤ M) :
    ((jointImage t s k).card : ℝ) ≤
      (((Ico s (s+2^k)).filter (Tall k m)).card:ℝ) + ((k+1000*m+1:ℕ):ℝ)^2*M := by
  exact image_step_flex (L := k+1000*m) (D := 6*m/5) (k := k) (s := s)
    (by omega) (by omega) ht hM

end Collatz.Barrier.Strong
