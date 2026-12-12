import Collatz.MeanEndpoint
import Collatz.MeanPowers

/-!
# From two dilation estimates to flatness of a whole octave

Compare fixed powers of two and three without rounding. The grid
of endpoints uses only integer cross-products.
-/

namespace Collatz.Mean

open Collatz.Passage

def Stable (B u : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
    |avg (u*N) f - avg N f| ≤ ε

theorem Stable.mul {B u v : ℕ} (hu : Stable B u) (hv : Stable B v)
    (hp : 0 < v) : Stable B (u*v) := by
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

theorem Stable.pow {B u : ℕ} (h : Stable B u) (hp : 0 < u) (a : ℕ) :
    Stable B (u^a) := by
  induction a with
  | zero =>
    intro ε he
    exact ⟨0, fun _ _ _ _ => by simpa using he.le⟩
  | succ a ih =>
    rw [pow_succ]
    exact ih.mul h hp

theorem Stable.grid {B u : ℕ} (h : Stable B u) (hp : 0 < u)
    (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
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

private theorem grid_flat {u v B : ℕ} (hu : Stable B u) (hv : Stable B v)
    (hp : 0 < u) (hlt : u < v) (ε : ℝ) (he : 0 < ε)
    (hd : (v:ℝ) ≤ (1+ε/3)*u) : ∃ N₀ : ℕ,
    ∀ n ≥ N₀, ∀ m ≥ n, m ≤ 2*n → ∀ f, Label B f → |avg m f - avg n f| ≤ ε := by
  obtain ⟨k,hk⟩ := octave_grid u v hp hlt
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
  have h₄ := abs_le.mp (endpoint_ratio hf (by positivity) h₁ (by positivity) h₃)
  have h₅ := abs_le.mp (hU m (by omega) f hf i hi)
  have h₆ := abs_le.mp (hV n (by omega) f hf i hi)
  rw [abs_le]
  constructor <;> linarith only [h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

/-- Dilation stability at 2 and 3 makes the averages nearly constant
on every sufficiently large octave, uniformly in the label. -/
theorem flat (B : ℕ) (h₂ : Stable B 2) (h₃ : Stable B 3) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ n, m ≤ 2*n → ∀ f, Label B f →
      |avg m f - avg n f| ≤ ε := by
  obtain ⟨a,b,h | h⟩ := small_ratio (ε/3) (by positivity)
  · exact grid_flat (h₂.pow (by decide) a) (h₃.pow (by decide) b) (by positivity)
      (by exact_mod_cast h.1) ε he (by push_cast; exact h.2)
  · exact grid_flat (h₃.pow (by decide) b) (h₂.pow (by decide) a) (by positivity)
      (by exact_mod_cast h.1) ε he (by push_cast; exact h.2)

end Collatz.Mean
