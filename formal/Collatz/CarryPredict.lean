import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Collatz.CarryValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting unpredictable digits in a finite hidden list

A record and the successive errors of any causal predictor determine all
revealed digits. An upper bound on the mass of an individual list at a
fixed record then bounds the expected predictor error from below.
-/

namespace Collatz.Carry

open Finset
noncomputable section

variable {Ω S B H : Type*} [Fintype Ω] [Fintype S] [Fintype B] [DecidableEq B] {n : ℕ}

def errCount (word guess : Fin n → B) :=
  (univ.filter fun i => word i ≠ guess i).card

def errors (word guess : Fin n → B) (i : Fin n) : Option B :=
  if word i = guess i then none else some (word i)

def letterCost (x : ℝ) : Option B → ℝ
  | none => 1
  | some _ => x

omit [Fintype B] in
theorem error_cost (word guess : Fin n → B) (x : ℝ) :
    (∏ i, letterCost x (errors word guess i)) = x ^ errCount word guess := by
  unfold errCount
  rw [← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : word i = guess i <;> simp [errors, h, letterCost]

omit [DecidableEq B] in
theorem total_cost (w : S → ℝ) (x : ℝ) (n : ℕ) :
    (∑ t : S × (Fin n → Option B), w t.1 * ∏ i, letterCost x (t.2 i)) =
      (∑ s, w s) * (1 + Fintype.card B * x)^n := by
  rw [Fintype.sum_prod_type]
  have h : (∑ y : Fin n → Option B, ∏ i, letterCost x (y i)) =
      (1 + Fintype.card B * x)^n := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Option B) (fun _ => letterCost x)]
    simp [Fintype.sum_option, letterCost, nsmul_eq_mul]
  simp only [← mul_sum, h, ← sum_mul]

/-- Each observation state is known from the record and earlier digits. -/
def Causal (summary : Ω → S) (word : Ω → Fin n → B) (state : Fin n → Ω → H) :=
  ∀ i x y, summary x = summary y → (∀ j < i, word x j = word y j) →
    state i x = state i y

omit [Fintype Ω] [Fintype B] [Fintype S] in
theorem decode (summary : Ω → S) (word : Ω → Fin n → B)
    (hinj : Function.Injective (fun x => (summary x, word x)))
    (guess : Ω → Fin n → B)
    (hc : Causal summary word (fun i x => guess x i)) :
    Function.Injective (fun x => (summary x, errors (word x) (guess x))) := by
  intro x y h
  have hs : summary x = summary y := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  apply hinj
  apply Prod.ext hs
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hg : guess x i = guess y i := hc i x y hs ih
    have hh : errors (word x) (guess x) i = errors (word y) (guess y) i := congrFun he i
    change word x i = word y i
    unfold errors at hh
    rw [hg] at hh
    split at hh <;> split at hh <;> simp_all

theorem predict_weight (summary : Ω → S) (word guess : Ω → Fin n → B)
    (hinj : Function.Injective (fun x => (summary x, word x)))
    (hc : Causal summary word (fun i x => guess x i))
    (p : Ω → ℝ) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h : ∀ x, p x ≤ w (summary x)) (x : ℝ) (hx : 0 ≤ x) :
    (∑ z, p z * x ^ errCount (word z) (guess z)) ≤
      (∑ s, w s) * (1 + Fintype.card B * x)^n := by
  classical
  let f (z : Ω) := (summary z, errors (word z) (guess z))
  let g (t : S × (Fin n → Option B)) := w t.1 * ∏ i, letterCost x (t.2 i)
  have hf : Function.Injective f := decode _ _ hinj _ hc
  rw [← total_cost]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g)
    (subset_univ (univ.image f)) ?_)
  · rw [sum_image hf.injOn]
    refine sum_le_sum fun z _ => ?_
    simp only [g,f,error_cost]
    exact mul_le_mul_of_nonneg_right (h z) (pow_nonneg hx _)
  · intro t _ _
    apply mul_nonneg (hw _)
    apply prod_nonneg
    intro i _
    cases t.2 i <;> simp [letterCost,hx]

/-- Collision uncertainty of a finite distribution. -/
def failure (p : B → ℝ) := 1 - ∑ b, p b ^ 2

omit [DecidableEq B] in
theorem min_error_le (p : B → ℝ) (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1)
    (g : B) (hg : ∀ b, p b ≤ p g) :
    1 - p g ≤ failure p := by
  have h : ∑ b, p b ^ 2 ≤ p g := by
    calc
      _ ≤ ∑ b, p b * p g := sum_le_sum fun b _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hg b) (hp b)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  unfold failure
  linarith

omit [DecidableEq B] in
private theorem lower_errors (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (E : Ω → ℕ) {x : ℝ} (hx : 0 < x) (hxu : x ≤ 1) {m : ℕ}
    (h : (∑ z, p z * x^E z) ≤ x^m / 2) :
    (m:ℝ)/2 ≤ ∑ z, p z * (E z:ℝ) := by
  have aux (z : Ω) : (m:ℝ)*x^m ≤ (E z:ℝ) * x^m + m*x^E z := by
    rcases le_total (E z) m with h₁ | h₁
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx.le hxu h₁) (Nat.cast_nonneg _)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
  have haux (z : Ω) : p z * ((m:ℝ)*x^m) ≤ p z * (E z:ℝ) * x^m + m*(p z*x^E z) :=
    (mul_le_mul_of_nonneg_left (aux z) (hp z)).trans_eq (by ring)
  have hu := sum_le_sum (s := univ) (fun z _ => haux z)
  rw [← sum_mul, hs, one_mul, sum_add_distrib, ← sum_mul, ← mul_sum] at hu
  apply (mul_le_mul_iff_left₀ (pow_pos hx m)).mp
  linarith only [hu, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)]

theorem predictor_lower [Nonempty B] (summary : Ω → S) (word : Ω → Fin n → B)
    (hinj : Function.Injective (fun x => (summary x, word x)))
    (state : Fin n → Ω → H) (hc : Causal summary word state)
    (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (h : ∀ z, p z ≤ w (summary z))
    (law : Fin n → H → B → ℝ) (hl : ∀ i y b, 0 ≤ law i y b)
    (hl' : ∀ i y, ∑ b, law i y b = 1)
    (cal : ∀ (i : Fin n) (g : H → B),
      (∑ z, p z * (if word z i ≠ g (state i z) then 1 else 0)) =
      ∑ z, p z * (1 - law i (state i z) (g (state i z))))
    {x : ℝ} (hx : 0 < x) (hxu : x ≤ 1) {m : ℕ}
    (ht : (∑ s, w s) * (1 + Fintype.card B * x)^n ≤ x^m / 2) :
    (m:ℝ)/2 ≤ ∑ i, ∑ z, p z * failure (law i (state i z)) := by
  have hmax (i : Fin n) (y : H) : ∃ b : B, ∀ a, law i y a ≤ law i y b := by
    obtain ⟨b,_,hb⟩ := exists_max_image univ (law i y) univ_nonempty
    exact ⟨b, fun a => hb a (mem_univ _)⟩
  choose g hg using hmax
  let guess (z : Ω) (i : Fin n) := g i (state i z)
  have hca : Causal summary word (fun i z => guess z i) :=
    fun i u v hv hpr => congrArg (g i) (hc i u v hv hpr)
  have hz := (predict_weight summary word guess hinj hca p w hw h x hx.le).trans ht
  refine (lower_errors p hp hs _ hx hxu hz).trans ?_
  simp only [errCount, ← sum_boole, mul_sum, guess]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [cal i (g i)]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (min_error_le _ (hl _ _) (hl' _ _) (g _ _) (hg i (state i z))) (hp _)

/-- Sufficiently long lists meet the finite predictor comparison at
positive linear error threshold, assuming exponential decay of the sum
of the per-record mass caps. One block multiplier works for every list. -/
theorem predictor_scales {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    {q c : ℕ} (hq : 0 < q) (hc : 0 < c) :
    ∃ (x : ℝ) (d M : ℕ), 0 < x ∧ x ≤ 1 ∧ 0 < d ∧
      ∀ m ≥ M, ∀ (n : ℕ) (w : ℝ), n ≤ c*(d*m) → 0 ≤ w → w ≤ θ^(d*m) →
        w * (1 + q*x)^n ≤ x^m / 2 := by
  have ht : (1:ℝ) < 1/θ := by rw [lt_div_iff₀ hθ, one_mul]; exact hθ'
  obtain ⟨u,hu,hu₁,hu₂⟩ := exists_pow_btwn hc.ne' ht (zero_lt_one.trans ht)
  have hu' : 1 < u := by
    by_contra! hh
    have := pow_le_one₀ hu.le hh (n := c)
    exact hu₁.not_ge this
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let x := min 1 ((u-1)/q)
  have hx : 0 < x := lt_min zero_lt_one (div_pos (sub_pos.mpr hu') hq')
  have hx₁ : x ≤ 1 := min_le_left _ _
  have hx₂ : 1 + q*x ≤ u := by
    have hx₃ := (le_div_iff₀ hq').mp (show x ≤ (u-1)/q from min_le_right _ _)
    linarith only [hx₃]
  let a := θ * (1 + q*x)^c
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by
    have hh := (pow_le_pow_left₀ (by positivity) hx₂ c).trans_lt hu₂
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hθ).mp hh)
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hx ha'
  have hd' : 0 < d := Nat.pos_of_ne_zero fun hh => by
    rw [hh, pow_zero] at hd
    exact hx₁.not_gt hd
  have hz := (div_lt_one hx).mpr hd
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) hz
  refine ⟨x,d,M,hx,hx₁,hd',?_⟩
  intro m hm n w hn _hw hw'
  have ht' := (pow_le_pow_of_le_one (div_nonneg (pow_pos ha _).le hx.le)
    hz.le hm).trans hM.le
  rw [div_pow, div_le_iff₀ (pow_pos hx _)] at ht'
  calc
    _ ≤ θ^(d*m) * (1+q*x)^(c*(d*m)) :=
      mul_le_mul hw' (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hn)
        (by positivity) (by positivity)
    _ = (a^d)^m := by unfold a; rw [pow_mul (1+q*x), ← pow_mul (θ * _), mul_pow]
    _ ≤ _ := ht'.trans_eq (by ring)

end
end Collatz.Carry
