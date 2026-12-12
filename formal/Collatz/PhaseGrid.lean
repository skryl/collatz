import Collatz.MeanFlat

/-!
# Comparing averages stable under given powers of two and three

Apply the octave argument for bounded functions to one pair of nearby
powers. Raising both to the product of the periods preserves the small
relative gap if the initial tolerance was chosen sufficiently small.
-/

namespace Collatz.Phase

open Collatz.Passage Finset Filter Topology

theorem endpoint_diff {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {m n : ℕ} (h : m ≤ n) : |avg n f - avg m f| ≤ ((n-m : ℕ) : ℝ) / n := by
  by_cases hn : n = 0
  · have hm := Nat.eq_zero_of_le_zero (hn ▸ h)
    simp [hn, hm]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [abs_le]
  refine ⟨?_, sub_le_iff_le_add'.mpr (avg_truncate n m f hf h)⟩
  have ha : (m:ℝ)*avg m f ≤ n*avg n f := by
    have hat (k : ℕ) : (k:ℝ) * avg k f = ∑ i ∈ range k, f i := by
      by_cases he : k = 0
      · simp [he]
      exact mul_div_cancel₀ _ (by exact_mod_cast he)
    rw [hat, hat]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => (hf i).1
  have hm := mul_le_mul_of_nonneg_left (avg_bound m f hf).2 (Nat.cast_nonneg (α := ℝ) (n-m))
  rw [neg_le, le_div_iff₀ hp]
  rw [Nat.cast_sub h] at hm ⊢
  linarith only [ha, hm]

theorem endpoint_ratio {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {m n : ℕ} (hm : 0 < m) (h : m ≤ n) {ε : ℝ} (he : 0 ≤ ε)
    (hr : (n:ℝ) ≤ (1+ε)*m) : |avg n f - avg m f| ≤ ε := by
  apply (endpoint_diff hf h).trans
  rw [Nat.cast_sub h, div_le_iff₀ (by exact_mod_cast hm.trans_le h : (0:ℝ) < n)]
  have h' : (m:ℝ) ≤ n := by exact_mod_cast h
  linarith only [hr, mul_le_mul_of_nonneg_left h' he]

def Stable (P : (ℕ → ℝ) → Prop) (u : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, P f →
    |avg (u*N) f - avg N f| ≤ ε

variable {P : (ℕ → ℝ) → Prop}

theorem Stable.mul {u v : ℕ} (hu : Stable P u) (hv : Stable P v)
    (hp : 0 < v) : Stable P (u*v) := by
  intro ε he
  obtain ⟨U, hU⟩ := hu (ε/2) (by positivity)
  obtain ⟨V, hV⟩ := hv (ε/2) (by positivity)
  refine ⟨max U V, ?_⟩
  intro N hN f hf
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hN
  rw [Nat.mul_assoc]
  apply (abs_sub_le _ (avg (v*N) f) _).trans
  exact (add_le_add (hU _ (h₁.trans (Nat.le_mul_of_pos_left _ hp)) _ hf)
    (hV _ h₂ _ hf)).trans_eq (add_halves ε)

theorem Stable.pow {u : ℕ} (h : Stable P u) (hp : 0 < u) (a : ℕ) :
    Stable P (u^a) := by
  induction a with
  | zero =>
    intro ε he
    exact ⟨0, fun _ _ _ _ => by simpa using he.le⟩
  | succ a ih =>
    rw [pow_succ]
    exact ih.mul h hp

theorem Stable.grid {u : ℕ} (h : Stable P u) (hp : 0 < u)
    (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, P f →
      ∀ i ≤ k, |avg (u^i*N) f - avg N f| ≤ ε := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro n _ f _ i hi
    have : i = 0 := by omega
    simpa [this] using he.le
  | succ k ih =>
    obtain ⟨N₀,h₀⟩ := ih
    obtain ⟨N₁,h₁⟩ := h.pow hp (k+1) ε he
    refine ⟨max N₀ N₁, ?_⟩
    intro n hn f hf i hi
    obtain ⟨hl,hr⟩ := max_le_iff.mp hn
    rcases hi.eq_or_lt with rfl | hi
    · exact h₁ _ hr _ hf
    · exact h₀ _ hl _ hf i (by omega)

private theorem grid_aux (hb : ∀ f, P f → ∀ n, f n ∈ Set.Icc (0:ℝ) 1) {u v : ℕ} (hu : Stable P u) (hv : Stable P v)
    (hp : 0 < u) (hlt : u < v) (ε : ℝ) (he : 0 < ε)
    (hd : (v:ℝ) ≤ (1+ε/3)*u) : ∃ N₀ : ℕ,
    ∀ n ≥ N₀, ∀ m ≥ n, m ≤ 2*n → ∀ f, P f → |avg m f - avg n f| ≤ ε := by
  obtain ⟨k,hk⟩ := Mean.octave_grid u v hp hlt
  obtain ⟨U,hU⟩ := hu.grid hp (ε/3) (by positivity) k
  obtain ⟨V,hV⟩ := hv.grid (hp.trans hlt) (ε/3) (by positivity) k
  refine ⟨U+V+1,?_⟩
  intro n hn m hm hmn f hf
  obtain ⟨i,hi,h₁,h₂⟩ := hk n (by omega) m hm hmn
  have h₃ : ((v^i*n : ℕ):ℝ) ≤ (1+ε/3)*((u^i*m : ℕ):ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < u by exact_mod_cast hp)
    rw [← mul_assoc, mul_comm (u:ℝ) (1+ε/3)]
    exact (show (u:ℝ) * ((v^i*n : ℕ):ℝ) ≤ v * ((u^i*m : ℕ):ℝ)
      by exact_mod_cast h₂).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hm' : 0 < m := by omega
  have h₄ := abs_le.mp (endpoint_ratio (hb f hf) (by positivity) h₁ (by positivity) h₃)
  have h₅ := abs_le.mp (hU m (by omega) f hf i hi)
  have h₆ := abs_le.mp (hV n (by omega) f hf i hi)
  rw [abs_le]
  constructor <;> linarith only [h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

private theorem tolerance (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (1+δ)^k ≤ 1+ε := by
  have h : Tendsto (fun t : ℝ => t^k) (𝓝[>] 1) (𝓝 1) := by
    have hh :=
      (continuousAt_id (x := (1:ℝ))).pow k |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
    have hf : (id : ℝ → ℝ)^k = fun t => t^k := by ext; simp
    rw [hf] at hh
    simpa only [id_eq, one_pow] using hh
  obtain ⟨t, ht, hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds (lt_add_of_pos_right 1 he)))).exists
  exact ⟨t-1, sub_pos.mpr ht, by rw [add_sub_cancel]; exact hu.le⟩

private theorem nearly {x y r s : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ r*y) (hr : r^k ≤ s) :
    x^k ≤ s*y^k :=
  (pow_le_pow_left₀ hx h k).trans ((mul_pow r y k).trans_le
    (mul_le_mul_of_nonneg_right hr (pow_nonneg hy k)))

theorem grid_flat {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (P : (ℕ → ℝ) → Prop) (hb : ∀ f, P f → ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (h₂ : Stable P (2^d)) (h₃ : Stable P (3^e)) (ε : ℝ) (heps : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ n, m ≤ 2*n → ∀ f, P f → |avg m f - avg n f| ≤ ε := by
  obtain ⟨δ,hδ,hr⟩ := tolerance (d*e) (show 0 < ε/3 by positivity)
  obtain ⟨a,b,h⟩ := Mean.small_ratio δ hδ
  have hA : Stable P ((2^a)^(d*e)) := by
    rw [← pow_mul, show a*(d*e) = d*(a*e) by ring, pow_mul]
    exact h₂.pow (by positivity) _
  have hB : Stable P ((3^b)^(d*e)) := by
    rw [← pow_mul, show b*(d*e) = e*(b*d) by ring, pow_mul]
    exact h₃.pow (by positivity) _
  rcases h with h | h
  · have hlt := pow_lt_pow_left₀ h.1 (by positivity) (Nat.mul_pos hd he).ne'
    exact grid_aux hb hA hB (by positivity) (by exact_mod_cast hlt) ε heps (by
      push_cast
      exact nearly (by positivity) (by positivity) h.2 hr)
  · have hlt := pow_lt_pow_left₀ h.1 (by positivity) (Nat.mul_pos hd he).ne'
    exact grid_aux hb hB hA (by positivity) (by exact_mod_cast hlt) ε heps (by
      push_cast
      exact nearly (by positivity) (by positivity) h.2 hr)

end Collatz.Phase
