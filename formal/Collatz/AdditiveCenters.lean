import Collatz.AdditiveTransition
import Collatz.AdditiveProducts
import Collatz.AdditiveProgression

/-!
# Independent choices of labels, clocks and centers on additive equations
-/

namespace Collatz.Additive

open Finset Mean Passage Clock Filter Topology

/-- The center can depend on both the sample size and the label.
The error is uniform over all labels in the indexed family. -/
structure Approx {I : Type} (f : I → ℕ → ℝ) (u : ℕ → I → ℝ) : Prop where
  vals : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1
  center : ∀ N i, u N i ∈ Set.Icc (0:ℝ) 1
  bound : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ i,
    Small N (δ*N) (fun n => (f i n:ℂ) - u N i)

private theorem norm_le {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : ‖(x:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem Approx.products {I J K : Type} {f : I → ℕ → ℝ} {g : J → ℕ → ℝ} {h : K → ℕ → ℝ}
    {u : ℕ → I → ℝ} {v : ℕ → J → ℝ} {w : ℕ → K → ℝ}
    (hf : Approx f u) (hg : Approx g v) (hh : Approx h w) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i j k, Factors N ε (fun n => f i n) (fun n => g j n)
      (fun n => h k n) (u N i) (v N j) (w N k) := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [eventually_ge_atTop 1,hf.bound _ hd,hg.bound _ hd,hh.bound _ hd]
    with N hN h₁ h₂ h₃
  intro i j k
  exact factors hN _ _ _ _ _ _ (norm_le (hf.center N i)) (norm_le (hg.center N j))
    (fun n => norm_le (hg.vals j n)) (fun n => norm_le (hh.vals k n)) he
    (h₁ i) (h₂ j) (h₃ k)

theorem Regular.approx {I : Type} {f : I → ℕ → ℝ} (h : Regular f) :
    Approx f (fun N i => avg N (f i)) := by
  refine ⟨h.bound,fun N i => avg_bound N _ (h.bound i),?_⟩
  intro δ hd
  obtain ⟨K,hK⟩ := h.fourier δ hd
  filter_upwards [eventually_ge_atTop K] with N hn
  intro i z hz
  simpa only [Complex.ofReal_sub] using hK _ hn i z hz

/-- All pairs of an eventually invariant label and its natural mean. -/
def Labels (B : ℕ) := {p : (ℕ → ℝ) × ℝ // Label B p.1 ∧
    Tendsto (fun n => avg n p.1) atTop (𝓝 p.2)}

theorem label_approx (B : ℕ) :
    Approx (fun p : Labels B => p.val.1) (fun _ p => p.val.2) := by
  refine ⟨fun p => p.property.1.bound,?_,?_⟩
  · intro _ p
    exact isClosed_Icc.mem_of_tendsto p.property.2 (Eventually.of_forall p.property.1.avg)
  intro δ hd
  obtain ⟨K,hK⟩ := fourier B δ hd
  filter_upwards [eventually_ge_atTop K] with N hn
  intro p z hz
  simpa only [Complex.ofReal_sub] using hK _ hn _ p.property.1 _ p.property.2 z hz

theorem clock_approx {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}
    {E : ℕ → ℕ → Prop} (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) :
    Approx (hit E) (fun N k => h*gaussian a b (displacement a b N k)) := by
  refine ⟨hit_bound E,?_,?_⟩
  · intro N k
    have hu : gaussian a b (displacement a b N k) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨MeasureTheory.measureReal_nonneg,MeasureTheory.measureReal_le_one⟩
    exact ⟨mul_nonneg hh.1 hu.1, (mul_le_mul hh.2 hu.2 hu.1 zero_le_one).trans_eq (one_mul _)⟩
  intro δ hd
  obtain ⟨K,hK⟩ := clock_fourier ht hh hp hr δ hd
  filter_upwards [eventually_ge_atTop K] with N hn
  intro k z hz
  simpa only [Complex.ofReal_sub] using hK _ hn k z hz

end Collatz.Additive
