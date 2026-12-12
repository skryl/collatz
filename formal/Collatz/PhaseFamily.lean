import Collatz.MeanPairs
import Collatz.DigitSample

/-!
# Periodic labels for two clocks, with an optional deadline

The label F i z j k n is sampled at the start n. Its two phases j,k
count shortcut steps and odd inputs. The index i can select a different
label or deadline at each sample size. The offset z charges time already
elapsed against that deadline. For unrestricted clock residues we take
a=b=0 and labels independent of z.
-/

namespace Collatz.Phase

open Passage

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℕ → ℝ

/-- Outside at most B exceptional states, uniformly in the sample label i. -/
def Regular (a b : ℕ) (F : Table) (i n : ℕ) : Prop :=
  ∀ z j k, F i z (j+1) (k+n%2) n = F i (z+(a+b*(n%2))) j k (shortcut n)

structure Family (B d e a b : ℕ) (F : Table) : Prop where
  steps : 0 < d
  odds : 0 < e
  bound : ∀ i z j k n, F i z j k n ∈ Set.Icc (0:ℝ) 1
  step : ∀ i, ∃ S : Finset ℕ, S.card ≤ B ∧ ∀ n ∉ S, Regular a b F i n
  period : ∀ i z j k, F i z (j+d) k = F i z j k
  period' : ∀ i z j k, F i z j (k+e) = F i z j k
  close : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i z j k,
    |avg N (F i (z+t) j k) - avg N (F i z j k)| ≤ ε

variable {B d e a b : ℕ} {F : Table}

theorem Family.repeated (hf : Family B d e a b F) (i z x y j k : ℕ) :
    F i z (j+x*d) (k+y*e) = F i z j k := by
  induction x with
  | zero =>
    simp only [zero_mul, add_zero]
    induction y with
    | zero => simp
    | succ y hy => rw [Nat.succ_mul, ← add_assoc, hf.period', hy]
  | succ x hx => rw [Nat.succ_mul, ← add_assoc, hf.period, hx]

theorem Family.reduce (hf : Family B d e a b F) (i z j k : ℕ) :
    F i z j k = F i z (j%d) (k%e) := by
  have h := hf.repeated i z (j/d) (k/e) (j%d) (k%e)
  rw [mul_comm (j/d), mul_comm (k/e), Nat.mod_add_div, Nat.mod_add_div] at h
  exact h

theorem regular_iterate (i z j k t n : ℕ) (hn : ∀ l < t, Regular a b F i (shortcut^[l] n)) :
    F i z (j+t) (k+oddInputs t n) n =
      F i (z+(a*t+b*oddInputs t n)) j k (shortcut^[t] n) := by
  induction t generalizing n z with
  | zero => simp [oddInputs]
  | succ t ih =>
    have hw : Regular a b F i n := hn 0 (Nat.zero_lt_succ _)
    have hv (l : ℕ) (hl : l < t) : Regular a b F i (shortcut^[l] (shortcut n)) :=
      hn (l+1) (Nat.succ_lt_succ hl)
    rw [oddInputs, ← add_assoc, ← add_assoc, hw,
      Function.iterate_succ_apply, ih _ _ hv]
    congr 1
    ring

/-- Balanced merger allows both clocks to be run back to any residue.
The offset at the meeting point is the same on both paths. -/
theorem Family.merger (hf : Family B d e a b F) (i z j k t D n : ℕ)
    (hn : ∀ x < D, ∀ l < t, Regular a b F i (shortcut^[l] (n+x))) (hm : BalancedMerger t D n) (r : ℕ) (hr : r < D) :
    F i z j k (n+r) = F i z j k n := by
  let u := j+t*(d-1)
  let v := k+oddInputs t n*(e-1)
  have ha : u+t = j+t*d := by
    rw [show d = d-1+1 from (Nat.sub_add_cancel hf.steps).symm]
    unfold u
    ring
  have hb : v + oddInputs t n = k + oddInputs t n * e := by
    rw [show e = e-1+1 from (Nat.sub_add_cancel hf.odds).symm]
    unfold v
    ring
  obtain ⟨hc,hv⟩ := hm r hr
  rw [← hf.repeated i z t (oddInputs t n) j k, ← ha, ← hb]
  have h := regular_iterate i z u v t (n+r) (hn r hr)
  rw [hc, hv] at h
  exact h.trans (regular_iterate i z u v t n (hn 0 (by omega))).symm

end Collatz.Phase
