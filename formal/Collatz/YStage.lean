import Collatz.TritAggregate
import Collatz.YBudget
import Collatz.YShapeCount
import Collatz.PacedYTable

/-!
# Uniform translated descent after stopping both blocks
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function
open scoped Classical

theorem card_one_at {W : ℕ} {c Q : ℝ} {a : Shape} {k m G H L J u v N : ℕ} {r R : ℝ}
    (hc₀ : 0 ≤ c) (hq : 0 ≤ Q)
    (hQ : c * (10726/10000000:ℝ)^10 * ((364410/10000)^6 * (3048548/1000000)) ≤ Q^4)
    (hw : Trit.Affordable W m c) (hr : 0 < r) (hr' : r ≤ 1) (hR : Trit.z*r ≤ 2*R)
    (hN : Q ≤ r^N) (hm : 1000 ≤ m) (hk : 1000*m ≤ k)
    (hk' : k ≤ N*m) {lo : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, AdmissibleAt W a H L J u v k m G n) :
    (S.card:ℝ) ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^(Trit.charge G) * R^k) := by
  obtain h | ⟨n,hn⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]
    have hR₀ : 0 ≤ R := by linarith only [hR, mul_pos Trit.z_pos hr]
    positivity
  have ha := hS n hn
  have h₁ := ha.tall k (by omega)
  have h₂ := ha.tall (k+1000*m) le_rfl
  rw [ha.fits.t] at h₁
  rw [ha.fits.last] at h₂
  exact Trit.cost_for hw hk (Nat.cast_nonneg _) hr hR h₁ h₂
    (ha.weighted_of_length rfl (by positivity) Trit.energy hm hk S hs hS)
    (budget_for hc₀ hq hQ hr.le hr' hN hk' ha.gap ha.first ha.last)

theorem card_one_of {a : Shape} {k m G H L J u v N : ℕ} {r R : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hR : Trit.z*r ≤ 2*R)
    (hN : (1235/1000000:ℝ) ≤ r^N) (hm : 1000 ≤ m) (hk : 1000*m ≤ k)
    (hk' : k ≤ N*m) {lo : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H L J u v k m G n) :
    (S.card:ℝ) ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^(Trit.charge G) * R^k) :=
  card_one_at (a := a) (by norm_num) (by norm_num) (by norm_num) (Trit.coarse_price m)
    hr hr' hR hN hm hk hk' S hs hS

theorem card_one {a : Shape} {k m G H L J u v : ℕ} (hm : 1000 ≤ m) (hk : 12100*m ≤ k)
    (hk' : k < 12100*(m+1)) {lo : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+2^k)
    (hS : ∀ n ∈ S, Admissible a H L J u v k m G n) :
    (S.card:ℝ) ≤ 10^30 * ((k:ℝ)+1) * (2^k * 2^G * (9653738/10000000:ℝ)^k) :=
  le_trans (card_one_of (R := 9653738/10000000) (G := G) (a := a) (H := H)
    (L := L) (J := J) (u := u) (v := v) (k := k) (by norm_num) (by norm_num) (by linarith only [Trit.z_le]) hold hm
    (by omega) (by omega) S hs hS) (by have : Trit.charge G ≤ G := Nat.sub_le ..; gcongr; norm_num)

def PricedRate (L A : ℕ) (V : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, L*m ≤ k → k < L*(m+1) → G ≤ A*m →
    (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^(Trit.charge G) * V^k

theorem PricedRate.weaken {L A : ℕ} {V : ℝ} (h : PricedRate L A V) (hv : 0 ≤ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, L*m ≤ k → k < L*(m+1) → G ≤ A*m →
      (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^G * V^k := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,fun k m G lo hk hk' hg => (hh k m G lo hk hk' hg).trans ?_⟩
  have : Trit.charge G ≤ G := Nat.sub_le ..
  gcongr; norm_num

/-- Retain three quarters of the variable slack. The fixed part of
the slope allowance may be chosen as a function of the block size. -/
def PricedAt (W : ℕ → ℕ) (L A : ℕ) (V : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, L*m ≤ k → k < L*(m+1) → G ≤ A*m →
    (((Ico lo (lo+2^k)).filter (TallAt k m (W m) G)).card:ℝ) ≤
      K * (2:ℝ)^k * 2^(Trit.charge G) * V^k

theorem uniform_at {W : ℕ → ℕ} {c Q : ℝ} {M L N A : ℕ} {r R V : ℝ} (hM : 1000 ≤ M)
    (hc₀ : 0 ≤ c) (hq : 0 ≤ Q)
    (hQ : c * (10726/10000000:ℝ)^10 * ((364410/10000)^6 * (3048548/1000000)) ≤ Q^4)
    (hw : ∀ m : ℕ, W m ≤ 11*m/5) (hcw : ∀ m, Trit.Affordable (W m) m c)
    (hc : A ≤ 70) (hL : 2000 ≤ L) (hL' : L ≤ 14000)
    (hN : Q ≤ r^N) (hNL : L*(M+1) ≤ N*M)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : Trit.z*r ≤ 2*R)
    (hV : R < V) (hV' : 1/2 ≤ V)
    (sep : ∀ {k m G : ℕ}, M ≤ m → L*m ≤ k → G ≤ A*m → Slide k m G) :
    PricedAt W L A V := by
  have hR₀ : 0 ≤ R := by linarith only [hR, mul_pos Trit.z_pos hr]
  obtain ⟨A,hA,ha⟩ := Trit.aggregate R V hR₀ hV 10
  refine ⟨2^(14000*M) + A, by positivity, ?_⟩
  intro k m G lo hk hk' hg
  have hkm := (Nat.mul_le_mul_right m hL).trans hk
  by_cases hm : M ≤ m
  · have hkN : k ≤ N*m := by
      have h₀ := Nat.mul_le_mul_left L hm
      have h₁ := Nat.mul_le_mul_right m hNL
      rw [Nat.mul_add, Nat.mul_one] at hk'
      rw [Nat.mul_right_comm L (M+1) m, Nat.mul_right_comm N M m,
        Nat.mul_add, Nat.mul_one] at h₁
      apply Nat.le_of_mul_le_mul_right _ (show 0 < M by omega)
      exact (Nat.mul_le_mul_right M hk'.le).trans (by rw [Nat.add_mul]; omega)
    rw [add_mul, add_mul, add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    apply ha k (Trit.charge G) _ (records k m lo) (fun w =>
      AdmissibleAt (W m) w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 k m G)
      (records_card_of_length (by omega))
    · intro n hn
      obtain ⟨hv,ht⟩ := mem_filter.mp hn
      exact record_exists_at (hw m) (sep hm hk hg) hkm
        (hg.trans (Nat.mul_le_mul_right m hc)) (mem_Ico.mp hv) ht
    · intro w _
      apply card_one_at (a := w.1) (H := w.2.1) (L := w.2.2.1) (J := w.2.2.2.1)
        (u := w.2.2.2.2.1) (v := w.2.2.2.2.2) (lo := lo)
        hc₀ hq hQ (hcw m) hr hr' hR hN (hM.trans hm) (by omega) hkN _
      · exact fun _ hn => mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1
      · exact fun _ hn => (mem_filter.mp hn).2
  · have := Nat.mul_le_mul hL' (show m+1 ≤ M by omega)
    apply (Trit.finite_period_of (N := 14000*M) hV'
      (G := Trit.charge G) (lo := lo) (k := k) (by omega) _).trans
    gcongr
    exact le_add_of_nonneg_right hA.le

theorem uniform_of_slide_from {M L N A : ℕ} {r R V : ℝ} (hM : 1000 ≤ M)
    (hc : A ≤ 70) (hL : 2000 ≤ L) (hL' : L ≤ 14000)
    (hN : (1235/1000000:ℝ) ≤ r^N) (hNL : L*(M+1) ≤ N*M)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : Trit.z*r ≤ 2*R)
    (hV : R < V) (hV' : 1/2 ≤ V)
    (sep : ∀ {k m G : ℕ}, M ≤ m → L*m ≤ k → G ≤ A*m → Slide k m G) :
    PricedRate L A V :=
  uniform_at (W := fun m => 11*m/5) hM (by norm_num) (by norm_num) (by norm_num)
    (fun _ => le_rfl) Trit.coarse_price hc hL hL' hN hNL hr hr' hR hV hV' sep

theorem uniform_of_slide {L N A : ℕ} {r R V : ℝ}
    (hc : A ≤ 70) (hL : 2000 ≤ L) (hL' : L ≤ 14000)
    (hN : (1235/1000000:ℝ) ≤ r^N) (hNL : L*1001 ≤ N*1000)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : Trit.z*r ≤ 2*R)
    (hV : R < V) (hV' : 1/2 ≤ V)
    (sep : ∀ {k m G : ℕ}, 1000 ≤ m → L*m ≤ k → G ≤ A*m → Slide k m G) :
    PricedRate L A V :=
  uniform_of_slide_from (M := 1000) (by decide) hc hL hL' hN hNL hr hr' hR hV hV' sep

theorem priced : PricedRate 12100 70 (965374/1000000) :=
  uniform_of_slide (R := 9653738/10000000) (A := 70) le_rfl (by norm_num) (by norm_num)
    hold (by norm_num) (by norm_num) (by norm_num) (by linarith only [Trit.z_le])
    (by norm_num) (by norm_num) slide

theorem uniform : UniformRate := priced.weaken (by norm_num)

theorem ordinary : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (Plan.Paced.stalled 64 B X).card * (B:ℝ)^(1271/25000:ℝ) ≤ K * X :=
  paced_ordinary uniform

theorem avoidance (r : ℝ) (hr : 965374/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (64*(X.log2+1)))).card:ℝ) ≤ K * X * r^R :=
  paced_avoidance uniform r hr

end Collatz.Barrier.Strong.Y
