import Collatz.BarrierSplitCollision
import Collatz.BarrierSplitList

/-!
# The collision cost after splitting at maximum height
-/

namespace Collatz.Barrier.Strong

open Finset

/-- A slab with prescribed odd count on its final piece. -/
def splitSlab (P t B u v : ℕ) : Finset ℕ :=
  (slab P t B).filter fun x => oddInputs (P-u) (piece u (P-u) x) = v

/-- Uniform fixed-count bound needed for the ternary suffixes. -/
def TritEnergy (a C : ℝ) : Prop :=
  ∀ (L v : ℕ) (j : ℤ), (∑ x ∈ ending L v, ∑ y ∈ ending L v,
    ∑ z ∈ ending L v, ∑ w ∈ ending L v,
    if ((offset L x:ℤ) - offset L y - offset L z + offset L w - j) % (3:ℤ)^v = 0 then
      a^oddInputs L x * a^oddInputs L y * a^oddInputs L z * a^oddInputs L w else 0) ≤
      C * (17171/50000:ℝ)^v * (1+a)^(4*L)

/-- At the initial block the power of three in the signed list size
combines with the trit rate, leaving one small cost per odd input. -/
theorem TritEnergy.first {a C : ℝ} (h : TritEnergy a C)
    (ha₀ : 0 ≤ a) (hC : 0 < C)
    {P L k f G B : ℕ} (hp : 0 < P) (hk : P ≤ k)
    (hs : 2^P ≤ 3^f * 2^G) (hb : B ≤ P*3^f*2^G) :
    energy (slab L f B) (high P (k+P) f L) (fun x => a^oddInputs L x) ≤
      20000*P*C*2^G*(103026/100000:ℝ)^f*(1+a)^(4*L) / 2^P := by
  obtain ⟨I,hJ,hj⟩ := first_trit_list (L := L) hp hk hs hb
  have hsub : slab L f B ⊆ ending L f := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have h₁ := energy_of_trit_list a ha₀ L f _ hsub _ I hj (h L f)
  have hc : (I.card:ℝ) * 2^P ≤ 20000*P*3^f*2^G := by exact_mod_cast hJ
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (2:ℝ)^P)).trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
  rw [show (103026/100000:ℝ) = 3*(17171/50000) by norm_num, mul_pow (3:ℝ)]
  ring

/-- The middle list is paid for by the powers kept at the chosen split. -/
theorem TritEnergy.middle {a C : ℝ} (h : TritEnergy a C)
    (ha : a = 1709000051/1000000000) (hC : 0 < C)
    {P J r s t u v B : ℕ} (hp : 12 ≤ P) (hs : NoSmall P r s)
    (hl : 2^P ≤ 2^u*3^v) (hb : B ≤ P*2^u*3^v) (hu : u ≤ J) :
    energy (splitSlab J t B u v) (high P r s J) (fun x => a^oddInputs J x) ≤
      40000*P*C*(1001/1000:ℝ)^u*(103026/100000:ℝ)^v*(1+a)^(4*J) / 2^P := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨I,hJ,hj⟩ := middle_offset_list (L := J) (t := t) hp hs hl hb
  have hA : splitSlab J t B u v ⊆ slab J t B := filter_subset _ _
  have h₁ := energy_of_offset_list a ha J t u v hu (splitSlab J t B u v)
    (hA.trans (filter_subset _ _)) (fun _ hx => (mem_filter.mp (hA hx)).2.1)
    (fun _ hx => (mem_filter.mp hx).2) (high P r s J) I
    (fun x hx y hy z hz w hw => hj x (hA hx) y (hA hy) z (hA hz) w (hA hw)) (h _ _)
  have hc : (I.card:ℝ) * 2^P ≤ 20000*P*2^u*3^v := by exact_mod_cast hJ
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (2:ℝ)^P)).trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [mul_pow (5005/10000:ℝ), show (103026/100000:ℝ) = 3*(17171/50000) by norm_num,
    mul_pow (3:ℝ), show (1001/1000:ℝ) = 2 * (5005/10000) by norm_num,
    mul_pow (2:ℝ), ← pow_mul, show 4*J = 4*u + 4*(J-u) by omega, pow_add]
  exact le_of_eq (by ring)

/-- Combined energy estimate, retaining the sum of the two ternary lengths. -/
theorem TritEnergy.pair {a C : ℝ} (h : TritEnergy a C)
    (ha : a = 1709000051/1000000000) (hC : 0 < C)
    {P L J k f G B₁ r s t u v B₂ : ℕ}
    (hp : 12 ≤ P) (hk : P ≤ k)
    (h₁ : 2^P ≤ 3^f * 2^G) (hb₁ : B₁ ≤ P*3^f*2^G)
    (hs : NoSmall P r s) (hl : 2^P ≤ 2^u*3^v)
    (hb₂ : B₂ ≤ P*2^u*3^v) (hu : u ≤ J) :
    energy (slab L f B₁) (high P (k+P) f L) (fun x => a^oddInputs L x) *
    energy (splitSlab J t B₂ u v) (high P r s J) (fun x => a^oddInputs J x) ≤
      (40000*P*C)^2*2^G*(1001/1000:ℝ)^u*(103026/100000:ℝ)^(f+v)*
        (1+a)^(4*(L+J)) / 2^(2*P) := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have he₁ := TritEnergy.first h (L := L) ha₀ hC (by omega : 0 < P) hk h₁ hb₁
  have he₂ := TritEnergy.middle h (J := J) ha hC (t := t) hp hs hl hb₂ hu
  have hn : 0 ≤ energy (splitSlab J t B₂ u v) (high P r s J)
      (fun x => a^oddInputs J x) := by
    unfold energy
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity
  apply (mul_le_mul he₁ he₂ hn (by positivity)).trans
  have hc : 20000*(P:ℝ)*C ≤ 40000*P*C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hC.le
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) (by positivity))
      (by positivity)) (by positivity)) ?_
  rw [pow_add _ f, show 4*(L+J) = 4*L+4*J by omega, pow_add (1+a), two_mul P, pow_add (2:ℝ)]
  exact le_of_eq (by ring)

end Collatz.Barrier.Strong
