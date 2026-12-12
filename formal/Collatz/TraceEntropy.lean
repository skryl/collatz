import Collatz.TraceImage
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The binary entropy exponent for bounded shortcut images

A complete period of parity words gives the exact entropy threshold.
At current rank r with g bits already removed, drop g+1 more. The
exceptional counts then sum geometrically within O(log k) rounds.
-/

namespace Collatz.Trace

open Finset
open scoped Classical

/-- Binary entropy at the critical parity frequency log₃ 2. -/
noncomputable def parityEntropy : ℝ :=
  Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2

private theorem critical_frequency :
    5/8 ≤ Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 ≤ 12/19 := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  have h₁ := Real.log_le_log (by norm_num) (by norm_num : (3:ℝ)^5 ≤ 2^8)
  have h₂ := Real.log_le_log (by norm_num) (by norm_num : (2:ℝ)^19 ≤ 3^12)
  rw [Real.log_pow, Real.log_pow] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

private theorem tilt :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1/2 ∧ (5/3:ℝ) ≤ 3^u ∧
      (1:ℝ) + 3^u = 2^(parityEntropy+u) := by
  let p := Real.log 2 / Real.log 3
  have hp : 5/8 ≤ p ∧ p ≤ 12/19 := critical_frequency
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < 1-p := by linarith
  let b := p/(1-p)
  have hb : 5/3 ≤ b ∧ b ≤ 12/7 := by
    unfold b
    rw [le_div_iff₀ hp₁, div_le_iff₀ hp₁]
    constructor <;> linarith
  have hb₀ : 0 < b := by linarith
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u := Real.log b / Real.log 3
  have hu : (3:ℝ)^u = b := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold u
    rw [mul_div_cancel₀ _ hl.ne', Real.exp_log hb₀]
  refine ⟨u, div_nonneg (Real.log_nonneg (by linarith)) hl.le, ?_, hu.symm ▸ hb.1, ?_⟩
  · have hb₂ : b^2 ≤ 3 := (pow_le_pow_left₀ hb₀.le hb.2 2).trans (by norm_num)
    have hh := Real.log_le_log (by positivity) hb₂
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    exact (div_le_iff₀ hl).mpr (by linarith)
  · have hs : (1:ℝ)+b=(1-p)⁻¹ := by unfold b; field_simp; ring
    rw [hu, hs, Real.rpow_def_of_pos (by norm_num)]
    apply Eq.symm
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    change Real.log 2 * (Real.binEntropy p / Real.log 2 + u) = _
    rw [mul_add, mul_div_cancel₀ _ hl'.ne', Real.binEntropy, Real.log_inv, Real.log_inv]
    have hu' : Real.log 2 * u = p * Real.log b := by unfold u p; ring
    rw [hu']
    unfold b
    rw [Real.log_div hp₀.ne' hp₁.ne']
    ring

private theorem entropy_ratio :
    (4/3:ℝ) ≤ (2:ℝ)^(parityEntropy-1/2) := by
  obtain ⟨u,_,hu,hp,he⟩ := tilt
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (add_le_add_right hu parityEntropy)
  have hh : parityEntropy+(1/2:ℝ) = parityEntropy-1/2+1 := by ring
  rw [hh,← he,Real.rpow_add (by norm_num),Real.rpow_one] at h
  linarith only [h,hp]

theorem entropy_heavy (k R s : ℕ) (hr : R ≤ k) (A : Finset ℕ)
    (hA : ∀ n ∈ A, s ≤ n ∧ n < s+2^k)
    (hB : ∀ n ∈ A, 2^R ≤ 2*3^oddInputs k n) :
    (A.card : ℝ) ≤ 2 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*(k-R)) := by
  obtain ⟨u,hu,hu',_,he⟩ := tilt
  have hw (n : ℕ) (hn : n ∈ A) :
      (2:ℝ)^(u*R) ≤ 2 * ((3:ℝ)^u)^(oddInputs k n) := by
    have hd := hB n hn
    have hd' : (2:ℝ)^R ≤ 2 * 3^oddInputs k n := by exact_mod_cast hd
    have hh := Real.rpow_le_rpow (by positivity) hd' hu
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (R:ℝ),
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm _ u,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hu'.trans
      (by norm_num : (1/2:ℝ) ≤ 1))).trans_eq (Real.rpow_one _)
  have hs : (A.card:ℝ) * 2^(u*R) ≤ 2 * (1+(3:ℝ)^u)^k := by
    calc
      _ = ∑ _x ∈ A, 2^(u*R) := by simp
      _ ≤ ∑ x ∈ A, 2 * ((3:ℝ)^u)^oddInputs k x := sum_le_sum hw
      _ = 2 * ∑ x ∈ A, ((3:ℝ)^u)^oddInputs k x := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact interval_parity_sum k s A hA _ (by positivity)
  apply ((le_div_iff₀ (by positivity)).mpr hs).trans
  rw [he, ← Real.rpow_mul_natCast (by norm_num), mul_div_assoc,
    ← Real.rpow_sub (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr
    (Nat.cast_le (α := ℝ) |>.mpr hr))]

private theorem large_card (k R : ℕ) (hr : R ≤ k) :
    (((Icc 1 (2^k)).filter (fun n : ℕ => 2^R < shortcut^[k] n)).card : ℝ) ≤
      2 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*(k-R)) := by
  apply entropy_heavy k R 1 hr
  · intro x hx
    have := mem_Icc.mp (mem_filter.mp hx).1
    omega
  intro n hn
  obtain ⟨hx, ht⟩ := mem_filter.mp hn
  apply ht.le.trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  apply (endpoint_scaled k n).trans
  rw [show 2 ^ k * (2 * 3 ^ oddInputs k n) =
    3 ^ oddInputs k n * (2 * 2 ^ k) by ac_rfl]
  exact Nat.mul_le_mul_left _ (by have := (mem_Icc.mp hx).2; omega)

theorem parityEntropy_lower : 9/10 ≤ parityEntropy := by
  have h : (2:ℝ)^(2/5:ℝ) ≤ 4/3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ (0:ℕ)) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have ht := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
    (h.trans entropy_ratio)
  linarith only [ht]

theorem parityEntropy_lt : parityEntropy < 1 := by
  unfold parityEntropy
  rw [div_lt_one (Real.log_pos (by norm_num : (1:ℝ)<2)), Real.binEntropy_lt_log_two]
  linarith only [critical_frequency.1]

private theorem entropy_split (t k R : ℕ) (hr : R ≤ k) :
    ((imageSet (t+k) (2^k)).card : ℝ) ≤
      2 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*(k-R)) +
      (imageSet t (2^R)).card := by
  have sub : imageSet (t+k) (2^k) ⊆
      ((Icc 1 (2^k)).filter (fun n : ℕ => 2^R < shortcut^[k] n)).image (shortcut^[t+k]) ∪ imageSet t (2^R) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    by_cases h : 2^R < shortcut^[k] n
    · exact mem_union_left _ (mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,h⟩, rfl⟩)
    have hp (j : ℕ) : 0 < shortcut^[j] n := by
      induction j with
      | zero => exact (mem_Icc.mp hn).1
      | succ j ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
    exact mem_union_right _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨hp k, le_of_not_gt h⟩,
      (Function.iterate_add_apply shortcut t k n).symm⟩)
  have hs := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le le_rfl))
  apply (Nat.cast_le (α := ℝ) |>.mpr hs).trans
  rw [Nat.cast_add]
  exact add_le_add (large_card k R hr) le_rfl

private theorem gap_bound (g k : ℕ) (hg : g+1 ≤ k) :
    (4/3:ℝ)*(2:ℝ)^(parityEntropy*((k-(g+1):ℕ):ℝ) + (1/2:ℝ)*((2*g+1:ℕ):ℝ)) ≤
      (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*g) := by
  apply (mul_le_mul_of_nonneg_right entropy_ratio (by positivity)).trans
  rw [← Real.rpow_add (by norm_num), Nat.cast_sub hg]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right parityEntropy_lower (Nat.cast_nonneg (α := ℝ) g),
    Nat.cast_nonneg (α := ℝ) g]

private theorem gap_rounds (b k g t : ℕ) (ht : b*k ≤ t)
    (hn : k+(g+1) ≤ 2^b*(g+1)) :
    ((imageSet t (2^k)).card : ℝ) ≤
      16 * (2:ℝ)^(parityEntropy*k + (1/2:ℝ)*g) := by
  have hpos : 0 < parityEntropy := by linarith only [parityEntropy_lower]
  induction b generalizing k g t with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have hk : k=0 := by omega
    subst k
    apply (Nat.cast_le (α := ℝ) |>.mpr (imageSet_card_le t (2^0))).trans
    norm_num
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow (by norm_num) (by positivity))
  | succ b ih =>
    rw [Nat.succ_mul] at ht
    rw [show t=t-k+k by omega]
    apply (entropy_split _ _ (k-(g+1)) (by omega)).trans
    rw [show (16:ℝ) = 4+12 by norm_num, add_mul 4]
    apply add_le_add
    · have h : parityEntropy*k + 1/2*((k:ℝ)-((k-(g+1):ℕ):ℝ)) ≤
          parityEntropy*k + 1/2*(g:ℝ) + 1 := by
        have he : (k:ℝ) ≤ ((k-(g+1):ℕ):ℝ)+((g:ℝ)+1) := by
          exact_mod_cast (show k ≤ k-(g+1)+(g+1) by omega)
        linarith only [he]
      apply (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h)
          (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    by_cases hg : g+1 ≤ k
    · have htime : b*(k-(g+1)) ≤ t-k :=
        (Nat.mul_le_mul_left b (Nat.sub_le _ _)).trans (by omega)
      have hcap : k-(g+1)+(2*g+1+1) ≤ 2^b*(2*g+1+1) := by
        rw [show 2*g+1+1=2*(g+1) by omega, ← mul_assoc, ← pow_succ]
        omega
      apply (ih _ _ _ htime hcap).trans
      linarith only [gap_bound g k hg]
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ g+1)]
      apply (Nat.cast_le (α := ℝ) |>.mpr (imageSet_card_le _ (2^0))).trans
      rw [pow_zero, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))

/-- The number of shortcut steps for the exact bound. -/
def imageTime (k : ℕ) := (k.log2+1)*k

/-- The same exponent at every rank, with effective constant 16. -/
theorem imageSet_limit (k t : ℕ) (ht : imageTime k ≤ t) :
    ((imageSet t (2^k)).card : ℝ) ≤ 16 * (2:ℝ)^(parityEntropy*k) := by
  have hp : k < 2^(k.log2+1) := by
    by_cases h : k = 0
    · subst k
      positivity
    exact (Nat.log2_lt h).mp (Nat.lt_succ_self k.log2)
  simpa using gap_rounds (k.log2+1) k 0 t ht (by simpa using hp)

private theorem time_bound (k : ℕ) :
    (imageTime (k+2) : ℝ) ≤ 64 * (2:ℝ)^((2/5:ℝ)*k) := by
  have h : (1:ℝ)+1/8 ≤ (2:ℝ)^(1/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ (0:ℕ)) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hh := (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/8) k).trans
    (pow_le_pow_left₀ (by norm_num) h k)
  rw [← Real.rpow_mul_natCast (by norm_num)] at hh
  have ht : 1+(k:ℝ)/8 ≤ (2:ℝ)^((1/5:ℝ)*k) := by linarith only [hh]
  have hk : (k+2).log2 < k+2 :=
    (Nat.log2_lt (by omega : k+2 ≠ 0)).mpr (Nat.lt_two_pow_self)
  have hb : imageTime (k+2) ≤ (k+2)^2 := by
    rw [imageTime, pow_two]
    exact Nat.mul_le_mul_right _ hk
  apply (Nat.cast_le (α := ℝ) |>.mpr hb).trans
  push_cast
  have hm : (k:ℝ)+2 ≤ 8*2^((1/5:ℝ)*k) := by linarith only [ht]
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  · norm_num
  · congr 1
    push_cast
    ring

/-- A common upper bound on the retained count and the compressed depth
at the schedule k ↦ imageTime (k+2). -/
theorem octaveBudget_limit (k : ℕ) :
    (octaveBudget (fun i => imageTime (i+2)) k : ℝ) ≤
      192 * (2:ℝ)^(parityEntropy*k) := by
  unfold octaveBudget
  push_cast
  rw [show (192:ℝ)=64+128 by norm_num, add_mul 64]
  apply add_le_add
  · apply (imageSet_limit (k+2) _ le_rfl).trans
    push_cast
    have h : (2:ℝ)^(parityEntropy*((k:ℝ)+2)) ≤ 2^(parityEntropy*k+2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [parityEntropy_lt])
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)).trans_eq
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    ring
  · apply (mul_le_mul (time_bound k) (sqrt_rank k)
      (Nat.cast_nonneg _) (by positivity)).trans
    rw [mul_assoc, ← Real.rpow_add (by norm_num)]
    have hg : (2/5:ℝ)*k + (1/2*k+1) ≤ parityEntropy*k+1 := by
      linarith only [mul_le_mul_of_nonneg_right parityEntropy_lower (Nat.cast_nonneg (α := ℝ) k)]
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg)
        (by norm_num : (0:ℝ) ≤ 64)).trans_eq
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    ring

/-- A finite search can coalesce trajectories freely. Every explored
vertex either starts a path or comes from another explored vertex. -/
theorem explored_card (A S : Finset ℕ) (t M : ℕ) (ha : A ⊆ Icc 1 M)
    (hp : ∀ x ∈ A, x ∉ S → ∃ y ∈ A, shortcut y = x) :
    A.card ≤ (imageSet t M).card + t*S.card := by
  have h (i : ℕ) (x : ℕ) (hx : x ∈ A) :
      (∃ y ∈ A, shortcut^[i] y=x) ∨
        ∃ j < i, ∃ y ∈ S, shortcut^[j] y=x := by
    induction i generalizing x with
    | zero => exact Or.inl ⟨x,hx,rfl⟩
    | succ i ih =>
      by_cases hs : x ∈ S
      · exact Or.inr ⟨0,Nat.succ_pos _,x,hs,rfl⟩
      obtain ⟨y,hy,rfl⟩ := hp _ hx hs
      rcases ih y hy with ⟨u,hu,he⟩ | ⟨j,hj,u,hu,he⟩
      · exact Or.inl ⟨u,hu,by rw [Function.iterate_succ_apply',he]⟩
      · exact Or.inr ⟨j+1,Nat.succ_lt_succ hj,u,hu,
          by rw [Function.iterate_succ_apply',he]⟩
  let tail := fun j : ℕ => S.image (shortcut^[j])
  have sub : A ⊆ imageSet t M ∪ (range t).biUnion tail := by
    intro x hx
    rcases h t x hx with ⟨u,hu,he⟩ | ⟨j,hj,u,hu,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨u,ha hu,he⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_range.mpr hj,mem_image.mpr ⟨u,hu,he⟩⟩)
  have hb := card_biUnion_le_card_mul (range t) tail S.card (fun _ _ => card_image_le)
  rw [card_range] at hb
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hb))

theorem explored_card_limit (A S : Finset ℕ) (k : ℕ) (ha : A ⊆ Icc 1 (2^k))
    (hp : ∀ x ∈ A, x ∉ S → ∃ y ∈ A, shortcut y = x) :
    (A.card : ℝ) ≤ 16 * (2:ℝ)^(parityEntropy*k) +
      (imageTime k : ℝ)*S.card := by
  apply (Nat.cast_le (α := ℝ) |>.mpr (explored_card A S (imageTime k) _ ha hp)).trans
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add (imageSet_limit _ _ le_rfl) le_rfl

/-- All common forward iterates act injectively on periodic points. -/
theorem periodic_inj (A : Finset ℕ) (t : ℕ)
    (hp : ∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) :
    Set.InjOn (shortcut^[t]) (A : Set ℕ) := by
  intro x hx y hy h
  obtain ⟨p, hpx, hpx'⟩ := hp x hx
  obtain ⟨q, hqy, hqy'⟩ := hp y hy
  have he₁ : shortcut^[p*q*t] x = x :=
    ((Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt shortcut p x from hpx') q).mul_const t)
  have he₂ : shortcut^[p*q*t] y = y :=
    ((Function.IsPeriodicPt.const_mul (show Function.IsPeriodicPt shortcut q y from hqy') p).mul_const t)
  have ht : t ≤ p*q*t := Nat.le_mul_of_pos_left _ (by positivity)
  have hh := congrArg (shortcut^[p*q*t-t]) h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel ht, he₁, he₂] at hh
  exact hh

/-- Any selection of periodic points is injected by a common positive
iterate. No bound is imposed on visits beyond the selected interval. -/
theorem periodic_card_le_image (A : Finset ℕ) (t M : ℕ) (ha : A ⊆ Icc 1 M)
    (hp : ∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) :
    A.card ≤ (imageSet t M).card := by
  apply card_le_card_of_injOn (shortcut^[t])
  · exact fun x hx => mem_image.mpr ⟨x,ha hx,rfl⟩
  · exact periodic_inj A t hp

theorem periodic_card_limit (A : Finset ℕ) (k : ℕ) (ha : A ⊆ Icc 1 (2^k))
    (hp : ∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) :
    (A.card : ℝ) ≤ 16 * (2:ℝ)^(parityEntropy*k) := by
  apply (Nat.cast_le (α := ℝ) |>.mpr
    (periodic_card_le_image A (imageTime k) _ ha hp)).trans
  exact imageSet_limit _ _ le_rfl

end Collatz.Trace
