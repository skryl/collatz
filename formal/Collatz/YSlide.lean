import Collatz.YTall
import Collatz.SharpObstruction
import Collatz.BarrierSlide
import Collatz.Parity

/-!
# Sliding a block stopped at the ternary budget

The two active blocks stop after a prescribed number of odd inputs,
or at the binary length cap. The last allowed start of the moving block
is obtained by applying this rule in reverse from time k.
-/

namespace Collatz.Barrier.Strong.Y

open Function

private theorem counts_step (n i : ℕ) :
    oddInputs i n ≤ oddInputs (i+1) n ∧ oddInputs (i+1) n ≤ oddInputs i n + 1 := by
  rw [oddInputs_add_steps]
  simp only [oddInputs]
  omega

theorem count_le (i n : ℕ) : oddInputs i n ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => exact (counts_step n i).2.trans (Nat.succ_le_succ ih)

private theorem counts_mono (n : ℕ) : Monotone (fun i => oddInputs i n) :=
  monotone_nat_of_le_succ fun i => (counts_step n i).1

private theorem intermediate {n i j a : ℕ} (hij : i ≤ j)
    (hi : oddInputs i n ≤ a) (hj : a ≤ oddInputs j n) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ oddInputs t n = a := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨i, le_rfl, le_rfl, le_antisymm hi hj⟩
  | succ j h ih =>
    by_cases hl : a ≤ oddInputs j n
    · obtain ⟨t,ht,ht',he⟩ := ih hl
      exact ⟨t,ht,ht'.trans (by omega),he⟩
    · have := (counts_step n j).2
      exact ⟨j+1, by omega, le_rfl, by omega⟩

/-- Initial length and count, capped in both coordinates. -/
private theorem left_length (n m : ℕ) :
    ∃ L, 631*m ≤ L ∧ L ≤ 1000*m ∧ oddInputs L n ≤ 631*m ∧
      (L = 1000*m ∨ oddInputs L n = 631*m) := by
  by_cases h : oddInputs (1000*m) n ≤ 631*m
  · exact ⟨1000*m, by omega, le_rfl, h, Or.inl rfl⟩
  obtain ⟨L,_,hu,he⟩ := intermediate (i := 0) (j := 1000*m) (a := 631*m) (n := n)
    (Nat.zero_le _) (by simp [oddInputs]) (by omega)
  exact ⟨L, by simpa [he] using count_le L n, hu, he.le, Or.inr he⟩

/-- Reverse cap, used solely to specify the last allowed start. -/
private theorem right_length (n k m : ℕ) (hk : 1000*m ≤ k) :
    ∃ R, R ≤ 1000*m ∧ oddInputs k n ≤ oddInputs (k-R) n + 631*m ∧
      (R = 1000*m ∨ oddInputs k n = oddInputs (k-R) n + 631*m) := by
  by_cases h : oddInputs k n ≤ oddInputs (k-1000*m) n + 631*m
  · exact ⟨1000*m, le_rfl, h, Or.inl rfl⟩
  obtain ⟨j,hl,hu,he⟩ := intermediate (i := k-1000*m) (j := k)
    (a := oddInputs k n - 631*m) (n := n) (by omega) (by omega) (by omega)
  refine ⟨k-j, by omega, ?_, Or.inr ?_⟩ <;> rw [Nat.sub_sub_self hu, he] <;> omega

set_option exponentiation.threshold 2048 in
private theorem budget_lower (m : ℕ) : 2^(1000*m) ≤ 3^(631*m) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

set_option exponentiation.threshold 2048 in
private theorem budget_upper (m : ℕ) : 3^(1262*m) ≤ 2^(2002*m) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- Arithmetic separation needed for the variable-length argument.
The translated length j and the common endpoint parameter U represent
the two possibly distinct lengths of the stopped outer blocks. -/
def Slide (k m G : ℕ) : Prop :=
  ∀ {j U : ℕ}, ∀ s : ℕ → ℕ, k ≤ j+1000*m-U → U ≤ 1000*m → U+U ≤ j →
    2^(1000*m) ≤ 3^(s U) → 3^(s U) ≤ 2^(1000*m+1002*m) →
    2^k ≤ 3^(s (j-U))*2^(11*m/5+G) →
    (∀ i, s i ≤ s (i+1) ∧ s (i+1) ≤ s i+1) →
    ∃ i, U ≤ i ∧ i+U ≤ j ∧ NoSmall (1000*m) (j+1000*m-i) (s i)

set_option exponentiation.threshold 2048 in
/-- The original Padé parameters supply separation at rank 12100m. -/
theorem slide {k m G : ℕ} (hm : 1000 ≤ m) (hk : 12100*m ≤ k) (hg : G ≤ 70*m) :
    Slide k m G := by
  intro j U s hj hu hu' h₀ h₁ ht hs
  have h₂ : 1000*m+6570*m ≤ s (j-U) := by
    have h := Nat.pow_le_pow_left ht 200
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (s (j-U)) 200, pow_mul 3] at h
    have hp := h.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by decide : 3^200 ≤ (2:ℕ)^317) (s (j-U))))
    rw [← pow_mul, ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hp
    omega
  exact slide_general (P := 1000*m) (B := 1002*m) (A := 11000*m) (C := 6570*m)
    (fun {a c u v} ha hcc =>
      obstruction_of_bounds 57 21 19 38 36 229 144 11 (min (a/114) (c/72))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Pade.main_small Pade.rem_small (by omega) (by intros; omega))
    s (by omega) (by omega) (by omega) hu hu' h₀ h₁ h₂ hs

private theorem moving {k m G n L R : ℕ} (hslide : Slide k m G) (hk : 2000*m ≤ k)
    (hg : G ≤ 70*m) (ht : Tall k m G n)
    (hl : 631*m ≤ L) (hu : L ≤ 1000*m) (hc : oddInputs L n ≤ 631*m)
    (hr : R ≤ 1000*m) (he : oddInputs k n ≤ oddInputs (k-R) n + 631*m) :
    ∃ b, L ≤ b ∧ b ≤ k-R ∧ NoSmall (1000*m) (k+1000*m-b)
      (min (oddInputs (b+1000*m) n) (oddInputs b n+631*m)) := by
  let s (b : ℕ) := min (oddInputs (b+1000*m) n) (oddInputs b n+631*m)
  let t (i : ℕ) := s (L+(i-R))
  have h₀ : 2^(1000*m) ≤ 3^(t R) := by
    have hh := ht (L+1000*m) (by omega)
    have h₁ : 2^(1000*m) ≤ 3^oddInputs (L+1000*m) n := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (11*m/5+G))
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide)
        (show 1000*m+(11*m/5+G) ≤ L+1000*m by omega)).trans hh
    simp only [t, s, Nat.sub_self, add_zero]
    rcases le_total (oddInputs (L+1000*m) n) (oddInputs L n + 631*m) with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact (budget_lower m).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ : 3^(t R) ≤ 2^(1000*m+1002*m) := by
    rw [show 1000*m+1002*m = 2002*m by omega]
    refine le_trans ?_ (budget_upper m)
    simp only [t, s, Nat.sub_self, add_zero]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^k ≤ 3^(t (k+R-L-R))*2^(11*m/5+G) := by
    have hj : oddInputs k n ≤ oddInputs (k-R+1000*m) n := counts_mono n (show k ≤ k-R+1000*m by omega)
    apply (ht k (by omega)).trans
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    unfold t s
    rw [show L+(k+R-L-R-R) = k-R by omega]
    omega
  have h₃ : ∀ i, t i ≤ t (i+1) ∧ t (i+1) ≤ t i+1 := by
    intro i
    by_cases h : i < R
    · simp only [t, Nat.sub_eq_zero_of_le (show i ≤ R by omega),
        Nat.sub_eq_zero_of_le (show i+1 ≤ R by omega)]
      omega
    let b := L+(i-R)
    have h₄ := counts_step n b
    have h₅ := counts_step n (b+1000*m)
    unfold t s
    rw [show L+(i+1-R) = b+1 by unfold b; omega, show b+1+1000*m = b+1000*m+1 by omega]
    change min (oddInputs (b+1000*m) n) (oddInputs b n+631*m) ≤ _ ∧
      _ ≤ min (oddInputs (b+1000*m) n) (oddInputs b n+631*m)+1
    omega
  obtain ⟨i,hi,hi',hs⟩ := hslide (j := k+R-L) (U := R) t (by omega) hr (by omega)
    h₀ h₁ h₂ h₃
  refine ⟨L+(i-R), by omega, by omega, ?_⟩
  rw [show k+1000*m-(L+(i-R)) = k+R-L+1000*m-i by omega]
  exact hs

private theorem choose_middle {k b R m n : ℕ} (hb : b ≤ k-R) (hr : R ≤ 1000*m)
    (hk : 1000*m ≤ k)
    (he : R = 1000*m ∨ oddInputs k n = oddInputs (k-R) n+631*m) :
    ∃ J, J ≤ 1000*m ∧ b+J ≤ k ∧
      oddInputs (b+J) n = min (oddInputs (b+1000*m) n) (oddInputs b n+631*m) ∧
      (J = 1000*m ∨ oddInputs (b+J) n = oddInputs b n+631*m) := by
  by_cases h : b+1000*m ≤ k ∧ oddInputs (b+1000*m) n ≤ oddInputs b n+631*m
  · exact ⟨1000*m, le_rfl, h.1, (min_eq_left h.2).symm, Or.inl rfl⟩
  have hj : oddInputs b n + 631*m ≤ oddInputs (min (b+1000*m) k) n := by
    rcases le_total (b+1000*m) k with h₁ | h₁
    · rw [min_eq_left h₁]
      omega
    · rw [min_eq_right h₁]
      have hc : oddInputs b n ≤ oddInputs (k-R) n := counts_mono n hb
      rcases he with hr' | he
      · rw [show k = b+1000*m by omega]
        omega
      · omega
  obtain ⟨t,ht,ht',htn⟩ := intermediate (i := b) (by omega) (by omega) hj
  have hu : oddInputs t n ≤ oddInputs (b+1000*m) n := counts_mono n (by omega)
  exact ⟨t-b, by omega, by omega, by rw [Nat.add_sub_of_le ht]; omega,
    Or.inr (by rw [Nat.add_sub_of_le ht, htn])⟩

/-- No regularity exclusion is required. Both active counts are at most
631 m, and the shorter active words still supply the needed height. -/
theorem separated_at {k m W G n : ℕ} (hw : W ≤ 11*m/5) (hslide : Slide k m G) (hk : 2000*m ≤ k)
    (hg : G ≤ 70*m) (ht : TallAt k m W G n) :
    ∃ L b J, L ≤ 1000*m ∧ L ≤ b ∧ J ≤ 1000*m ∧ b+J ≤ k ∧
      oddInputs L n ≤ 631*m ∧ 2^(1000*m) ≤ 3^oddInputs L n * 2^(W+G) ∧
      oddInputs (b+J) n - oddInputs b n ≤ 631*m ∧
      (J = 1000*m ∨ 2^(1000*m) ≤ 3^(oddInputs (b+J) n - oddInputs b n)) ∧
      NoSmall (1000*m) (k+1000*m-b) (oddInputs (b+J) n) := by
  obtain ⟨L,hL,hL',hc,hd⟩ := left_length n m
  obtain ⟨R,hr,he,he'⟩ := right_length n k m (by omega)
  obtain ⟨b,hb,hb',hs⟩ := moving hslide hk hg (ht.tall hw) hL hL' hc hr he
  obtain ⟨J,hj,hj',h₁,h₂⟩ := choose_middle hb' hr (by omega) he'
  refine ⟨L,b,J,hL',hb,hj,hj',hc,?_,by omega,?_,by rw [h₁]; exact hs⟩
  · rcases hd with h|h
    · rw [h]; exact ht _ (by omega)
    · rw [h]
      exact (budget_lower m).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · rcases h₂ with h|h
    · exact Or.inl h
    · right
      rw [h, Nat.add_sub_cancel_left]
      exact budget_lower m

theorem separated_of_slide {k m G n : ℕ} (hslide : Slide k m G) (hk : 2000*m ≤ k)
    (hg : G ≤ 70*m) (ht : Tall k m G n) :
    ∃ L b J, L ≤ 1000*m ∧ L ≤ b ∧ J ≤ 1000*m ∧ b+J ≤ k ∧
      oddInputs L n ≤ 631*m ∧ 2^(1000*m) ≤ 3^oddInputs L n * 2^(11*m/5+G) ∧
      oddInputs (b+J) n - oddInputs b n ≤ 631*m ∧
      (J = 1000*m ∨ 2^(1000*m) ≤ 3^(oddInputs (b+J) n - oddInputs b n)) ∧
      NoSmall (1000*m) (k+1000*m-b) (oddInputs (b+J) n) :=
  separated_at le_rfl hslide hk hg ht

theorem separated {k m G n : ℕ} (hm : 1000 ≤ m) (hk : 12100*m ≤ k)
    (hg : G ≤ 70*m) (ht : Tall k m G n) :
    ∃ L b J, L ≤ 1000*m ∧ L ≤ b ∧ J ≤ 1000*m ∧ b+J ≤ k ∧
      oddInputs L n ≤ 631*m ∧ 2^(1000*m) ≤ 3^oddInputs L n * 2^(11*m/5+G) ∧
      oddInputs (b+J) n - oddInputs b n ≤ 631*m ∧
      (J = 1000*m ∨ 2^(1000*m) ≤ 3^(oddInputs (b+J) n - oddInputs b n)) ∧
      NoSmall (1000*m) (k+1000*m-b) (oddInputs (b+J) n) := by
  exact separated_of_slide (slide hm hk hg) (by omega) hg ht

end Collatz.Barrier.Strong.Y
