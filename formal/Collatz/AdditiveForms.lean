import Collatz.AdditiveTriple

/-!
# Cancellation for three variables satisfying one equation

Use a modulus larger than either side of the equation and coprime
to every coefficient. The three changes of frequency preserve
Parseval. This gives an estimate independent of the sizes of the
coefficients, including an estimate for three-term progressions.
-/

namespace Collatz.Additive

open Finset ComplexConjugate

noncomputable section

/-- Weighted solutions to `a*i+b*j+r=c*k+t` in a cube of side `N`. -/
def form (N a b c r t : ℕ) (f g h : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
    if a*i+b*j+r = c*k+t then f i * g j * h k else 0

/-- A uniform bound on a finite exponential sum. -/
def Small (N : ℕ) (U : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ range N, f i * z^i‖ ≤ U

private def wave (N : ℕ) (f : ℕ → ℂ) (ζ : ℂ) (l : ℕ) : ℂ :=
  ∑ i ∈ range N, f i * (ζ^l)^i

private theorem form_dft (N a b c r t : ℕ) (f g h : ℕ → ℂ) {M : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hm : a*N+b*N+c*N+r+t < M) :
    (M:ℂ) * form N a b c r t f g h =
      ∑ l ∈ range M, wave N f (ζ^a) l * wave N g (ζ^b) l *
        wave N h (ζ^c)⁻¹ l * ((ζ^l)^r * ((ζ^l)^t)⁻¹) := by
  have hex (l : ℕ) :
      wave N f (ζ^a) l * wave N g (ζ^b) l * wave N h (ζ^c)⁻¹ l *
        ((ζ^l)^r * ((ζ^l)^t)⁻¹) =
        ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
        f i * ((ζ^a)^l)^i * (g j * ((ζ^b)^l)^j) *
          (h k * (((ζ^c)⁻¹)^l)^k) * ((ζ^l)^r * ((ζ^l)^t)⁻¹) := by
    unfold wave
    rw [sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum (a := f i * ((ζ^a)^l)^i), sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
  simp only [form, hex, mul_sum]
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun k hk => ?_
  have ha := Nat.mul_le_mul_left a (mem_range.mp hi).le
  have hb := Nat.mul_le_mul_left b (mem_range.mp hj).le
  have hc := Nat.mul_le_mul_left c (mem_range.mp hk).le
  have hi' : a*i+b*j+r < M := by omega
  have hj' : c*k+t < M := by omega
  calc
    _ = (f i * g j * h k) * (if a*i+b*j+r = c*k+t then (M:ℂ) else 0) := by
      split <;> ring
    _ = _ := by
      rw [← orthog hζ hi' hj', mul_sum]
      refine sum_congr rfl fun l _ => ?_
      have hu : ‖(ζ^l)^(c*k+t)‖ = 1 := by
        rw [norm_pow, norm_pow, hζ.norm'_eq_one (by omega), one_pow, one_pow]
      rw [← Complex.inv_eq_conj hu, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul,
        pow_right_comm ζ a l, pow_right_comm ζ b l, inv_pow, pow_right_comm ζ c l,
        inv_pow, mul_inv]
      ring

private theorem wave_energy (N : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hN : N ≤ M) :
    ∑ l ∈ range M, ‖wave N f ζ l‖^2 ≤ (M:ℝ)*N := by
  unfold wave
  rw [parseval N f hζ hN]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  calc
    _ ≤ ∑ _i ∈ range N, (1:ℝ)^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) _
    _ = _ := by simp

private theorem wave_product (N : ℕ) (f g h : ℕ → ℂ)
    {U : ℝ} (hu : 0 ≤ U) (hf : Small N U f)
    (hg : ∀ i, ‖g i‖ ≤ 1) (hh : ∀ i, ‖h i‖ ≤ 1)
    {M : ℕ} (hm : 0 < M) (hn : N ≤ M) {x y z : ℂ}
    (hx : IsPrimitiveRoot x M) (hy : IsPrimitiveRoot y M) (hz : IsPrimitiveRoot z M) :
    ∑ l ∈ range M, ‖wave N f x l‖ * ‖wave N g y l‖ * ‖wave N h z l‖ ≤
      M * (U * N) := by
  calc
    _ ≤ ∑ l ∈ range M, (U/2) * (‖wave N g y l‖^2 + ‖wave N h z l‖^2) := by
      refine sum_le_sum fun l _ => ?_
      rw [mul_assoc]
      have hf₀ := hf (x^l) (by rw [norm_pow, hx.norm'_eq_one hm.ne', one_pow])
      refine (mul_le_mul_of_nonneg_right hf₀ (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hu
      nlinarith [sq_nonneg (‖wave N g y l‖ - ‖wave N h z l‖)]
    _ ≤ U/2 * (M*N + M*N : ℝ) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (wave_energy N g hg hy hn) (wave_energy N h hh hz hn)) (by positivity)
    _ = _ := by ring

/-- One factor has uniform cancellation and the other two are bounded
in modulus by one. -/
def Cancels (N : ℕ) (U : ℝ) (f g h : ℕ → ℂ) : Prop :=
  (Small N U f ∧ (∀ n, ‖g n‖ ≤ 1) ∧ ∀ n, ‖h n‖ ≤ 1) ∨
  (Small N U g ∧ (∀ n, ‖f n‖ ≤ 1) ∧ ∀ n, ‖h n‖ ≤ 1) ∨
  (Small N U h ∧ (∀ n, ‖f n‖ ≤ 1) ∧ ∀ n, ‖g n‖ ≤ 1)

/-- Fourier cancellation of any one factor bounds every translated
equation, independently of the three positive integer coefficients. -/
theorem form_bound (N a b c r t : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f g h : ℕ → ℂ) {U : ℝ} (hu : 0 ≤ U) (hs : Cancels N U f g h) :
    ‖form N a b c r t f g h‖ ≤ U*N := by
  let K := a*N+b*N+c*N+r+t
  let M := 1 + a*b*c*K
  have hK : K < M := by
    have := Nat.le_mul_of_pos_left K (show 0 < a*b*c by positivity)
    unfold M
    omega
  have hn : N ≤ M := by
    have h := Nat.le_mul_of_pos_left N ha
    unfold K at hK
    omega
  have hm : 0 < M := Nat.zero_le K |>.trans_lt hK
  have hcop : Nat.Coprime (a*b*c) M :=
    (Nat.coprime_add_mul_left_right _ _ _).mpr (by simp)
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at hcop
  let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hm.ne'
  have hx := hζ.pow_of_coprime a hcop.1.1
  have hy := hζ.pow_of_coprime b hcop.1.2
  have hz := (hζ.pow_of_coprime c hcop.2).inv
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < M)
  rw [← Complex.norm_natCast M, ← norm_mul, form_dft _ _ _ _ _ _ _ _ _ hζ hK,
    Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_inv, norm_pow, hζ.norm'_eq_one hm.ne', one_pow,
    inv_one, mul_one]
  rcases hs with ⟨hf,hg,hh⟩ | ⟨hg,hf,hh⟩ | ⟨hh,hf,hg⟩
  · exact wave_product N f g h hu hf hg hh hm hn hx hy hz
  · refine le_trans (le_of_eq ?_) (wave_product N g f h hu hg hf hh hm hn hy hx hz)
    exact sum_congr rfl fun _ _ => by ring
  · refine le_trans (le_of_eq ?_) (wave_product N h f g hu hh hf hg hm hn hz hx hy)
    exact sum_congr rfl fun _ _ => by ring

/-- Ordered three-term arithmetic progressions, including the diagonal.
Here `f` and `h` are the endpoints and `g` is the middle weight. -/
theorem three_term_bound (N : ℕ) (f g h : ℕ → ℂ) {U : ℝ}
    (hu : 0 ≤ U) (hs : Cancels N U f h g) :
    ‖∑ i ∈ range N, ∑ k ∈ range N, ∑ j ∈ range N,
      if i+k = 2*j then f i * h k * g j else 0‖ ≤ U*N := by
  simpa only [form, one_mul, add_zero] using
    form_bound N 1 1 2 0 0 one_pos one_pos (by decide) f h g hu hs

/-- All three weights can be replaced by their means. The error does
not depend on the coefficients or the target. -/
theorem form_factor (N a b c r t : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f g h : ℕ → ℂ) (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    {U : ℝ} (hU : 0 ≤ U) (hf' : Small N U (fun n => f n-u))
    (hg' : Small N U (fun n => g n-v)) (hh' : Small N U (fun n => h n-w)) :
    ‖form N a b c r t f g h - u*v*w*form N a b c r t 1 1 1‖ ≤ 3*U*N := by
  have hid : form N a b c r t f g h - u*v*w*form N a b c r t 1 1 1 =
      form N a b c r t (fun n => f n-u) g h +
      form N a b c r t (fun _ => u) (fun n => g n-v) h +
      form N a b c r t (fun _ => u) (fun _ => v) (fun n => h n-w) := by
    simp only [form, Pi.one_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split <;> ring
  rw [hid]
  have hb₁ := form_bound N a b c r t ha hb hc (fun n => f n-u) g h hU
    (.inl ⟨hf',hg,hh⟩)
  have hb₂ := form_bound N a b c r t ha hb hc (fun _ => u) (fun n => g n-v) h hU
    (.inr (.inl ⟨hg',fun _ => hu,hh⟩))
  have hb₃ := form_bound N a b c r t ha hb hc (fun _ => u) (fun _ => v) (fun n => h n-w) hU
    (.inr (.inr ⟨hh',fun _ => hu,fun _ => hv⟩))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hb₁ hb₂)) hb₃).trans_eq ?_)
  ring

end
end Collatz.Additive
