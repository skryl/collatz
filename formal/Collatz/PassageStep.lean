import Collatz.DigitTransfer
import Collatz.PassageBase
import Collatz.PassageRows
import Collatz.PassageShift
import Collatz.PassageSchedule
import Collatz.DigitBias

/-!
# Reducing the size of a sample while retaining first landings

Expose k parities and compare the resulting progressions after t
more steps. Both clocks can be shifted back outside a short initial
interval. The comparison therefore spends only k units of time.
-/

namespace Collatz.Passage

open Finset

private theorem small_ratio {a b k : ℕ} (hp : 0 < b) (h : a * 2^k ≤ b) :
    (a:ℝ)/b ≤ 1 / (2:ℝ)^k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

private theorem sample_bound (t g M b : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) :
    Digit.sample t g M b f ∈ Set.Icc (0:ℝ) 1 := by
  have h := avg_bound (2^t*M) (fun i => f (shortcut^[t] (b+3^g*i))) (fun _ => hf _)
  simpa only [Digit.sample, avg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem margin (k t R M g : ℕ) (hm : 2^(R+k) ≤ M) :
    2^(R+t) / ((3^g * (2^t*M) : ℕ) : ℝ) ≤ 1 / (2:ℝ)^k := by
  have hM := (Nat.two_pow_pos _).trans_le hm
  have h : 2^(R+t) * 2^k ≤ 3^g * (2^t*M) := by
    rw [add_comm R t, pow_add, mul_assoc, ← pow_add]
    exact (Nat.mul_le_mul_left _ hm).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact_mod_cast small_ratio (by positivity) h

private theorem row_step (R : ℕ) (A : Finset ℕ) (s t k M g b : ℕ)
    (hm : 2^(R+k) ≤ M) (hg : g ≤ k) (hb : b < 3^g) :
    Digit.sample t g M b (loss R A s) ≤
    avg (3^g*(2^t*M)) (loss R A (s+t)) + 1 / (2:ℝ)^k +
      ∑ j ∈ range k, Digit.total t j := by
  have ha := (le_abs_self _).trans
    (Digit.sample_transfer t g M b _ (loss_bound R A s) hb)
  have hc := (neg_le_abs _).trans
    ((avg_shift R A s t _).trans (margin k t R M g hm))
  have hd := sum_le_sum_of_subset_of_nonneg (range_mono hg)
    (fun i _ _ => Digit.total_nonneg t i)
  linarith only [ha, hc, hd]

private theorem truncate (N R t k M : ℕ) (A : Finset ℕ) (s : ℕ)
    (hm : 2^(R+k) ≤ M) (hl : 2^k*(2^t*M) ≤ N) (hu : N < 2^k*(2^t*(M+1))) :
    avg N (loss R A (s+(t+k))) ≤
      avg (2^k) (fun u => Digit.sample t (oddInputs k u) M
        (shortcut^[k] u) (loss R A s)) + 2 / (2:ℝ)^k := by
  let Q := 2^k*(2^t*M)
  have hb : 2^k*2^t * 2^k ≤ Q := by
    rw [mul_assoc]
    have hk : 2^k ≤ M := (Nat.pow_le_pow_right (by decide) (Nat.le_add_left k R)).trans hm
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
  have hQ := (Nat.two_pow_pos _).trans_le hm
  have hp : 0 < Q := by unfold Q; positivity
  have hr : N-Q ≤ 2^k * 2^t := by
    rw [Nat.mul_succ, Nat.mul_add] at hu
    unfold Q
    omega
  have he := small_ratio (hp.trans_le hl) ((Nat.mul_le_mul_right _ hr).trans (hb.trans hl))
  have hz : 2^(R+(t+k)) * 2^k ≤ Q := by
    rw [show R+(t+k) = k+t+R by omega, pow_add, pow_add, mul_assoc _ (2^R), ← pow_add (2:ℕ) R k]
    unfold Q
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  have h₁ : 2^(R+(t+k))/(Q:ℝ) ≤ 1/(2:ℝ)^k := by
    exact_mod_cast small_ratio hp hz
  have h₂ := (le_abs_self _).trans ((avg_shift R A s (t+k) Q).trans h₁)
  have h₃ := avg_truncate N Q _ (loss_bound R A (s+(t+k))) hl
  rw [← avg_sample]
  change avg N (loss R A (s + (t+k))) ≤
    avg Q (fun n => loss R A s (shortcut^[t+k] n)) + _
  simp only [div_eq_mul_inv] at h₂ h₃ he ⊢
  linarith only [h₂, h₃, he]

/-- A bound for all shorter prefixes applies to the original sample
with a summable error. No regularity of the landing set is required. -/
theorem step (x R N k t : ℕ) (A : Finset ℕ)
    (hN : 2^(x-1) ≤ N) (hu : N ≤ 2^x)
    (hk : 32 ≤ k) (hx : R + t + 2*k + 1 ≤ x)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ Y : ℕ, 2^R ≤ Y → Y ≤ 2^(x-k/32) →
      avg Y (loss R A (128*(x-k/32))) ≤ B) :
    avg N (loss R A (128*x)) ≤ B +
      (3 / (2:ℝ)^k + (∑ j ∈ range k, Digit.total t j) + (99/100:ℝ)^k) := by
  obtain ⟨M, hm, hl, hh, hY⟩ := schedule x R N k t hN hu hk hx
  let s := 128*x-(t+k)
  have hs : 128*x = s+(t+k) := by unfold s; omega
  have hd : 128*(x-k/32) ≤ s+t := by unfold s; omega
  rw [hs]
  apply (truncate N R t k M A s hm hl hh).trans
  have hn : 0 ≤ ∑ j ∈ range k, Digit.total t j :=
    sum_nonneg fun _ _ => Digit.total_nonneg _ _
  have hpos : 0 ≤ B + 1 / (2:ℝ)^k + ∑ j ∈ range k, Digit.total t j := by positivity
  have ha := avg_upper k (fun u => Digit.sample t (oddInputs k u) M
    (shortcut^[k] u) (loss R A s)) (fun _ => sample_bound _ _ _ _ _ (loss_bound _ _ _))
    hpos (fun u hu' hg => by
      have hl' := hY _ hg
      have he := (loss_mono R A _ _ _ hd).trans (h _ hl'.1 hl'.2)
      apply (row_step R A s t k M _ _ hm (by omega) (entry_lt k u hu')).trans
      exact add_le_add_left (add_le_add_left he _) _)
  apply (add_le_add_left ha _).trans
  exact le_of_eq (by ring)

end Collatz.Passage
