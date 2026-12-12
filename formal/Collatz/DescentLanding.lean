import Collatz.DescentBound

/-!
# First landings in a prescribed finite set

A start is rejected if it misses the threshold through the deadline or
if its first landing is in A. The descent schedule may jump past the
requested rank, so truncate the last rank drop at R and keep the first
crossing time. This gives a reconstruction interval at rank R itself.
-/

namespace Collatz.Descent

open Finset
open scoped Classical

/-- First crossing at shortcut time i, allowing time zero. -/
def FirstHit (R n i : ℕ) : Prop :=
  shortcut^[i] n ≤ 2 ^ R ∧ ∀ j < i, 2 ^ R < shortcut^[j] n

/-- No first crossing outside A occurs through time t. -/
def Rejected (R : ℕ) (A : Finset ℕ) (t n : ℕ) : Prop :=
  ∀ i ≤ t, FirstHit R n i → shortcut^[i] n ∈ A

/-- Rejected starts among all positive integers up to and including 2^x. -/
noncomputable def rejected (x R : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Icc 1 (2 ^ x)).filter (Rejected R A (128 * x))

theorem rejected_iff {R t n : ℕ} {A : Finset ℕ} :
    Rejected R A t n ↔ Avoids R t n ∨
      ∃ i ≤ t, FirstHit R n i ∧ shortcut^[i] n ∈ A := by
  constructor
  · intro h
    by_cases hc : ∃ i ≤ t, shortcut^[i] n ≤ 2 ^ R
    · let i := Nat.find hc
      have hi : i ≤ t := (Nat.find_spec hc).1
      have hf : FirstHit R n i := by
        refine ⟨(Nat.find_spec hc).2, fun j hj => lt_of_not_ge fun he => ?_⟩
        exact Nat.find_min hc hj ⟨by omega, he⟩
      exact Or.inr ⟨i, hi, hf, h i hi hf⟩
    · exact Or.inl fun i hi => lt_of_not_ge fun he => hc ⟨i, hi, he⟩
  · rintro (h | ⟨i, _, hi, ha⟩) j hj he
    · exact ((h j hj).not_ge he.1).elim
    · have : i = j := le_antisymm
        (le_of_not_gt fun h => (hi.2 j h).not_ge he.1)
        (le_of_not_gt fun h => (he.2 i h).not_ge hi.1)
      exact this ▸ ha

@[simp] theorem rejected_empty (x R : ℕ) : rejected x R ∅ = missed x R := by
  ext n
  simp only [rejected, missed, mem_filter, rejected_iff, notMem_empty, and_false,
    exists_false, or_false]

/-- Reconstruction intervals at all possible times and prescribed landings. -/
noncomputable def landingCover (r R : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range (128 * r + 1)).biUnion fun t => A.biUnion (fiber r R t)

/-- A choice of intermediate thresholds with a time budget. The exception
set includes the entire reconstruction interval at each failed stage. -/
structure Schedule (r R : ℕ) where
  target : ℕ → ℕ
  ready : ℕ → ℕ → Prop
  initial : ready r 0
  valid : ∀ q, R < q → R ≤ target q ∧ target q < q ∧ 9*q ≤ 10*target q+9
  budget : ∀ q t, R < q → ready q t → t + q ≤ 128*r
  advance : ∀ q t j, R < q → ready q t → R < target q → j ≤ q → ready (target q) (t+j)
  bad : Finset ℕ
  record : ∀ q t v, R < q → q ≤ r → t ≤ 128*r → 0 < v → v ≤ 2^q →
    2^(target q) < shortcut^[q] v → fiber r q t v ⊆ bad

noncomputable def fixedSchedule (r R : ℕ) : Schedule r R where
  target q := max R (lowerRank q)
  ready q t := t + 128 * q ≤ 128 * r
  initial := by simp
  valid q hq := by unfold lowerRank; omega
  budget q t _ h := by omega
  advance q t j _ ht hn hj := by have := rank_cost q; omega
  bad := cover r R
  record q t v hq hr ht hv hu hb := by
    intro n hn
    have hm : v ∈ badRank q :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,hu⟩, (Nat.pow_le_pow_right
        (by decide : 0 < 2) (le_max_right R (lowerRank q))).trans_lt hb⟩
    exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq.le, hr⟩, mem_biUnion.mpr ⟨t,
      mem_range.mpr (by omega), mem_biUnion.mpr ⟨v, hm, hn⟩⟩⟩

/-- Follow first crossings until a stage fails, or the first crossing of
the chosen threshold has occurred and its endpoint is in A. -/
private theorem route {r R n : ℕ} {A : Finset ℕ} (s₀ : Schedule r R) (hR : 8 ≤ R) (hn : n ∈ octave r)
    (h : Rejected R A (128 * r) n) (q : ℕ) (hq : R < q) (hm : q ≤ r)
    {t s : ℕ} (ht : s₀.ready q t) (hu : shortcut^[t] n ≤ 2 ^ q)
    (ha : Near q n t (shortcut^[t] n) s) (he : ∀ i < t, 2 ^ R < shortcut^[i] n) :
    n ∈ s₀.bad ∪ landingCover r R A := by
  induction q using Nat.strong_induction_on generalizing t s with
  | h q ih =>
    let p := s₀.target q
    obtain ⟨h₁, h₃, h₂⟩ := s₀.valid q hq
    have htime := s₀.budget q t hq ht
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h₁
    by_cases hc : ∃ j ≤ q, shortcut^[j] (shortcut^[t] n) ≤ 2 ^ p
    · let j := Nat.find hc
      have hj : j ≤ q := (Nat.find_spec hc).1
      have hz : shortcut^[j] (shortcut^[t] n) ≤ 2 ^ p := (Nat.find_spec hc).2
      have hp : ∀ i < j, 2 ^ p < shortcut^[i] (shortcut^[t] n) := by
        intro i hi
        exact lt_of_not_ge fun hi' => Nat.find_min hc hi ⟨by omega, hi'⟩
      obtain ⟨s', ha'⟩ := near_advance_wide (by omega : 8 ≤ q) h₂ h₃ ha hj hp
      have hj' : shortcut^[j] (shortcut^[t] n) = shortcut^[t+j] n := by
        rw [Nat.add_comm t, Function.iterate_add_apply]
      rw [hj'] at ha' hz
      have he' : ∀ i < t+j, 2 ^ R < shortcut^[i] n := by
        intro i hi
        by_cases hl : i < t
        · exact he _ hl
        · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
          rw [Function.iterate_add_apply]
          exact hpow.trans_lt (hp u (by omega))
      rcases h₁.eq_or_lt with hfinal | hnext
      · unfold p at hz
        rw [← hfinal] at ha' hz
        have hv := h (t+j) (by omega) ⟨hz, he'⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨t+j, mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨_, hv, mem_filter.mpr ⟨hn, s', ha'⟩⟩⟩)
      · have hcost := s₀.advance q t j hq ht hnext hj
        exact ih p h₃ hnext (by omega) hcost hz ha' he'
    · have hv : 2 ^ p < shortcut^[t] n :=
        lt_of_not_ge fun hz => hc ⟨0, Nat.zero_le _, hz⟩
      have hb : 2^p < shortcut^[q] (shortcut^[t] n) :=
        lt_of_not_ge fun hz => hc ⟨q, le_rfl, hz⟩
      exact mem_union_left _ (s₀.record q t _ hq hm (by omega)
        ((Nat.zero_le _).trans_lt hv) hu hb (mem_filter.mpr ⟨hn, s, ha⟩))

theorem scheduled_succ {R x : ℕ} (hR : 8 ≤ R) (hx : R ≤ x) (A : Finset ℕ)
    (s₀ : Schedule (x+1) R) :
    rejected (x+1) R A ⊆ rejected x R A ∪ (s₀.bad ∪ landingCover (x+1) R A) := by
  intro n hn
  obtain ⟨hi, h⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  by_cases he : n ≤ 2 ^ x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, he⟩,
      fun i hi => h i (by omega)⟩)
  · have hn' : n ∈ octave (x+1) := mem_Ioc.mpr ⟨lt_of_not_ge he, hu⟩
    exact mem_union_right _ (route s₀ hR hn' h (x+1) (Nat.lt_succ_of_le hx) le_rfl
      (t := 0) (s := 0) s₀.initial hu (by simp [Near]) (by simp))

theorem rejected_succ {R x : ℕ} (hR : 8 ≤ R) (hx : R ≤ x) (A : Finset ℕ) :
    rejected (x+1) R A ⊆ rejected x R A ∪ (cover (x+1) R ∪ landingCover (x+1) R A) :=
  scheduled_succ hR hx A (fixedSchedule (x+1) R)

/-- At or below the threshold, every sampled start is its own first landing. -/
theorem rejected_low {x R : ℕ} (hx : x ≤ R) (A : Finset ℕ) : rejected x R A ⊆ A := by
  intro n hn
  obtain ⟨hi, h⟩ := mem_filter.mp hn
  exact h 0 (Nat.zero_le _) ⟨(mem_Icc.mp hi).2.trans (Nat.pow_le_pow_right (by decide) hx),
    by simp⟩

theorem landingCover_card {r R : ℕ} (hR : 8 ≤ R) (hr : R ≤ r) (A : Finset ℕ) :
    ((landingCover r R A).card : ℝ) ≤
      16 * (128 * r + 1 : ℝ) * (R + 1 : ℝ) * A.card * 2 ^ (r-R) := by
  have hi : (landingCover r R A).card ≤ (range (128*r+1)).card *
      (A.card * (16 * (R+1) * 2^(r-R))) :=
    card_biUnion_le_card_mul _ _ _ fun t _ =>
      card_biUnion_le_card_mul _ _ _ fun v _ => fiber_card hR hr t v
  rw [card_range] at hi
  apply (Nat.cast_le (α := ℝ) |>.mpr hi).trans
  push_cast
  exact le_of_eq (by ring)

/-- Sum the losses from any schedule admitting the given bound on the
exception sets. The second summand counts prescribed landing sites. -/
theorem scheduled_card (x R : ℕ) (hR : 8 ≤ R) (A : Finset ℕ)
    (S : ∀ r : ℕ, Schedule r R) (E : ℝ) (he : 0 ≤ E)
    (hs : ∀ r : ℕ, (((S r).bad).card:ℝ) ≤ (128*r+1 : ℝ) * 2^r * E) :
    ((rejected x R A).card : ℝ) ≤
      2 * (128*x+1 : ℝ) * 2^x * E +
      32 * (128*x+1 : ℝ) * (R+1 : ℝ) * A.card * 2^(x-R) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ R
    · apply (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (rejected_low hx A))).trans
      apply le_add_of_nonneg_of_le (by positivity)
      rw [Nat.sub_eq_zero_of_le hx, pow_zero, mul_one]
      apply le_mul_of_one_le_left (by positivity)
      have hx' : (1 : ℝ) ≤ 128*x+1 := by linarith [Nat.cast_nonneg (α := ℝ) x]
      have hr' : (1 : ℝ) ≤ R+1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
      exact (by norm_num : (1:ℝ) ≤ 32 * 1 * 1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hr' (by norm_num) (by positivity))
    cases x with
    | zero => omega
    | succ x =>
      have hr : R ≤ x := by omega
      have hh := (card_le_card (scheduled_succ hR hr A (S (x+1)))).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      apply (Nat.cast_le (α := ℝ) |>.mpr hh).trans
      rw [Nat.cast_add, Nat.cast_add]
      apply (add_le_add (ih x (by omega)) (add_le_add (hs (x+1))
        (landingCover_card hR (by omega : R ≤ x+1) A))).trans
      rw [Nat.cast_succ, pow_succ, Nat.succ_sub hr, pow_succ (2 : ℝ) (x-R)]
      have hm : 0 ≤ E * 2^x := by positivity
      have hl : 0 ≤ (R+1 : ℝ) * A.card * 2^(x-R) := by positivity
      linarith only [hm, hl]

/-- A finite bound for missing the threshold or first landing in A.
The first term is the bound for missed descent. The second accounts
for reconstruction at all possible first landing times. -/
theorem rejected_card (x R : ℕ) (hR : 8 ≤ R) (A : Finset ℕ) :
    ((rejected x R A).card : ℝ) ≤
      2112 * (128*x+1 : ℝ) * (R+33 : ℝ) * (969/1000 : ℝ)^R * 2^x +
      32 * (128*x+1 : ℝ) * (R+1 : ℝ) * A.card * 2^(x-R) := by
  apply (scheduled_card x R hR A (fun r => fixedSchedule r R)
    (1056 * (R+33:ℝ) * (969/1000:ℝ)^R) (by positivity) (fun r =>
      (cover_card hR r).trans_eq (by ring))).trans_eq
  ring

/-- A forward invariant property at the starting point is still true
at the first landing, whenever there is one. -/
theorem anchors_subset_rejected (P : ℕ → Prop) (hp : ∀ n, P n → P (shortcut n)) (x R : ℕ) :
    anchors P (2^x) ⊆ rejected x R (anchors P (2^R)) := by
  intro n hn
  obtain ⟨hl, hu, he⟩ := mem_anchors.mp hn
  have h (i : ℕ) : 0 < shortcut^[i] n ∧ P (shortcut^[i] n) := by
    induction i with
    | zero => exact ⟨hl, he⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨shortcut_pos ih.1, hp _ ih.2⟩
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨hl, hu⟩, fun i _ hi => mem_anchors.mpr ⟨(h i).1, hi.1, (h i).2⟩⟩

/-- Transfer an upper bound from a lower rank for any property
preserved by a forward shortcut step. -/
theorem count_forward_le (P : ℕ → Prop) (hp : ∀ n, P n → P (shortcut n))
    (x R : ℕ) (hR : 8 ≤ R) :
    (count P (2^x) : ℝ) ≤
      2112 * (128*x+1 : ℝ) * (R+33 : ℝ) * (969/1000 : ℝ)^R * 2^x +
      32 * (128*x+1 : ℝ) * (R+1 : ℝ) * count P (2^R) * 2^(x-R) :=
  (Nat.cast_le.mpr (card_le_card (anchors_subset_rejected P hp x R))).trans
    (rejected_card x R hR _)

/-- Any failure of the ordinary Collatz conjecture is preserved along
the shortcut orbit, so the lower-rank count controls the larger one. -/
theorem count_fails_le (x R : ℕ) (hR : 8 ≤ R) :
    (count Fails (2^x) : ℝ) ≤
      2112 * (128*x+1 : ℝ) * (R+33 : ℝ) * (969/1000 : ℝ)^R * 2^x +
      32 * (128*x+1 : ℝ) * (R+1 : ℝ) * count Fails (2^R) * 2^(x-R) :=
  count_forward_le Fails (fun n => (fails_shortcut_iterate 1 n).mpr) x R hR

end Collatz.Descent
