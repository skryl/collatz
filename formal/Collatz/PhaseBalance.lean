import Collatz.PhaseDilation

/-!
# Equidistribution of a periodic family

Whole-period dilation invariance and the octave grid make the means
of consecutive phases close. This is uniform over all labels obeying
the prescribed bounds and periods, including labels varying with N.
-/

namespace Collatz.Phase

open Finset Passage

variable {B d e a b : ℕ} {F : Table}

private theorem Family.jumps (hf : Family B d e a b F)
    (ε : ℝ) (heps : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x z j k,
      |avg N (F x z (j+1) k) - avg N (F x z j k)| ≤ ε ∧
      |avg N (F x z j (k+1)) - avg N (F x z j k)| ≤ ε := by
  obtain ⟨L,hl⟩ := hf.flat (ε/3) (by positivity)
  obtain ⟨M,hm⟩ := hf.double (ε/3) (by positivity)
  obtain ⟨R,hr⟩ := hf.triple (ε/3) (by positivity)
  refine ⟨L+M+R,?_⟩
  intro N hn x z j k
  have h₁ := hm N (by omega) x z j k
  have h₂ := hr N (by omega) x z j k
  have h₃ := hl N (by omega) (2*N) (by omega) le_rfl x z (j+1) k
  have h₄ := hl N (by omega) (2*N) (by omega) le_rfl x z j k
  have h₅ := hl (2*N) (by omega) (3*N) (by omega) (by omega) x z j k
  simp only [Nat.add_zero, abs_le] at h₁ h₂
  rw [abs_le] at h₃ h₄ h₅
  rw [abs_le,abs_le]
  constructor
  · constructor <;> linarith only [h₁.1,h₁.2,h₃.1,h₃.2,heps]
  · constructor <;> linarith only [h₂.1,h₂.2,h₄.1,h₄.2,h₅.1,h₅.2]

private theorem walk (f : ℕ → ℕ → ℝ) (δ : ℝ)
    (h : ∀ j k, |f (j+1) k - f j k| ≤ δ ∧ |f j (k+1) - f j k| ≤ δ)
    (j k : ℕ) : |f j k - f 0 0| ≤ (j+k : ℝ)*δ := by
  induction k with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      exact (abs_sub_le _ _ _).trans ((add_le_add (h j 0).1 ih).trans_eq
        (by push_cast; ring))
  | succ k ih =>
    exact (abs_sub_le _ _ _).trans ((add_le_add (h j k).2 ih).trans_eq
      (by push_cast; ring))

theorem Family.comparison (hf : Family B d e a b F)
    (ε : ℝ) (heps : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x z j k l m,
      |avg N (F x z j k) - avg N (F x z l m)| ≤ ε := by
  let δ := ε/2/(d+e : ℝ)
  have hd := hf.steps
  have he := hf.odds
  have hpos : (0:ℝ) < d+e := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N₀,h₀⟩ := hf.jumps δ hδ
  refine ⟨N₀,?_⟩
  intro N hn x z j k l m
  have ha (i r : ℕ) : |avg N (F x z i r) - avg N (F x z 0 0)| ≤ ε/2 := by
    rw [hf.reduce x z i r]
    apply (walk (fun u v => avg N (F x z u v)) δ (h₀ N hn x z) (i%d) (r%e)).trans
    have h : ((i%d:ℕ):ℝ) + (r%e:ℕ) ≤ d+e :=
      add_le_add (Nat.cast_le.mpr (Nat.mod_lt i hd).le) (Nat.cast_le.mpr (Nat.mod_lt r he).le)
    exact (mul_le_mul_of_nonneg_right h hδ.le).trans_eq (mul_div_cancel₀ _ hpos.ne')
  exact (abs_sub_le _ _ _).trans ((add_le_add (ha j k)
    ((abs_sub_comm _ _).trans_le (ha l m))).trans_eq (add_halves ε))

/-- Compare a phase with its share of the sum over the period rectangle. -/
theorem Family.balance (hf : Family B d e a b F)
    (ε : ℝ) (heps : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x z j k,
      |avg N (F x z j k) -
        avg N (fun n => ∑ i ∈ range d, ∑ r ∈ range e, F x z i r n) / (d*e)| ≤ ε := by
  obtain ⟨N₀,h₀⟩ := hf.comparison ε heps
  refine ⟨N₀,?_⟩
  intro N hn x z j k
  have hs : avg N (fun n => ∑ i ∈ range d, ∑ r ∈ range e, F x z i r n) =
      ∑ i ∈ range d, ∑ r ∈ range e, avg N (F x z i r) := by
    unfold avg
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun i _ => by rw [sum_comm,sum_div]
  have hd := hf.steps
  have he := hf.odds
  have hp : (0:ℝ) < d*e := by positivity
  rw [hs, abs_sub_le_iff]
  have ha : ∀ i r, -ε ≤ avg N (F x z j k) - avg N (F x z i r) ∧
      avg N (F x z j k) - avg N (F x z i r) ≤ ε :=
    fun i r => abs_le.mp (h₀ N hn x z j k i r)
  have hu := sum_le_sum (s := range d) fun i _ =>
    sum_le_sum (s := range e) fun r _ => (ha i r).2
  have hl := sum_le_sum (s := range d) fun i _ =>
    sum_le_sum (s := range e) fun r _ => (ha i r).1
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hu hl
  constructor
  · rw [sub_le_comm, le_div_iff₀ hp]
    linarith only [hu]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [hl]

end Collatz.Phase
