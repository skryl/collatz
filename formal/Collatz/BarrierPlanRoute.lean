import Collatz.DescentLanding

/-!
# The final stages of a short barrier transfer

At most 21 rounds suffice to descend from rank R + R / 1750 to R.
An individual round may use more bits than its initial rank. Split that
round in two for the transport estimate, charging one rank in the fiber.
-/

namespace Collatz.Barrier.Plan

open Finset Function Collatz.Descent
open scoped Classical

/-- Parameters common to the short-block and adaptive parts of the proof. -/
structure Scheme where
  liftRank : ℕ → ℕ
  stage : ℕ → ℕ
  budget : ℕ → ℕ
  duration : ℕ → ℕ
  drop : ℕ → ℕ
  localBase : ℝ
  base : ℝ
  base_ge : 1 / 2 < base
  local_pos : 0 < localBase
  local_le : localBase ≤ 1
  scales : ∀ R, R ≤ stage R ∧ stage R ≤ liftRank R ∧ liftRank R ≤ 2*R ∧ budget R ≤ 128*R
  duration_mono : Monotone duration
  drop_mono : Monotone drop
  room : ∀ q ≥ 10000000, 2 ≤ drop q ∧ 10*drop q ≤ q ∧ 2*duration q ≤ 3*q
  rounds : ∀ R ≥ 10000000, ∀ Q ≤ liftRank R,
    ∃ b, b * duration Q ≤ budget R ∧ Q - R ≤ b * drop R

variable (P : Scheme)

noncomputable def blocked (q : ℕ) : Finset ℕ :=
  (Icc 1 (2^q)).filter fun n => ∀ j ≤ P.duration q, 2^(q-P.drop q) < shortcut^[j] n

/-- Short barrier input, with a uniform constant at every rank. -/
def Rate : Prop := ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ,
  ((blocked P q).card : ℝ) ≤ K * (2:ℝ)^q * P.localBase^q

noncomputable def tier (R Q q : ℕ) : Finset ℕ :=
  (Icc q Q).biUnion fun r =>
    (range (P.budget R+1)).biUnion fun t =>
      (blocked P q).biUnion (fiber r (q-1) t)

noncomputable def spoiled (R Q : ℕ) : Finset ℕ :=
  (Ioc R Q).biUnion (tier P R Q)

noncomputable def lowerBad (R Q : ℕ) : Finset ℕ :=
  (Icc 1 (2^Q)).filter (Descent.Avoids R (P.budget R))

private theorem advance {q p n t v s j : ℕ} (hq : 10000000 ≤ q) (he : p = q-P.drop q)
    (hj : j ≤ P.duration q) (hp : ∀ i < j, 2^p < shortcut^[i] v)
    (ha : Near (q-1) n t v s) :
    ∃ s' : ℕ, Near (p-1) n (t+j) (shortcut^[j] v) s' := by
  obtain ⟨h₁,h₂,h₃⟩ := P.room q hq
  let i := j/2
  let k := j-i
  obtain ⟨s₁,ha₁⟩ := near_advance_wide (p := p) (j := i)
    (by omega) (by omega) (by omega) ha (by omega) (fun u hu => hp u (by omega))
  obtain ⟨s₂,ha₂⟩ := near_advance_wide (p := p-1) (j := k)
    (by omega) (by omega) (by omega) ha₁ (by omega)
    (fun u hu => by
      rw [← iterate_add_apply]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p-1 ≤ p)).trans_lt
        (hp (u+i) (by omega)))
  rw [show t+i+k=t+j by omega, ← iterate_add_apply, show k+i=j by omega] at ha₂
  exact ⟨s₂, ha₂⟩

private theorem route {R Q n r : ℕ}
    (hR : 10000000 ≤ R) (hn : n ∈ octave r) (hr : r ≤ Q)
    (hm : Descent.Avoids R (P.budget R) n) (b : ℕ) {q t s : ℕ}
    (hq : R < q) (hu : q ≤ r)
    (ht : t + b * (P.duration Q) ≤ P.budget R) (hg : q - R ≤ b * (P.drop R))
    (hv : shortcut^[t] n ≤ 2^q) (ha : Near (q-1) n t (shortcut^[t] n) s) :
    n ∈ spoiled P R Q := by
  induction b generalizing q t s with
  | zero => simp only [zero_mul] at hg; omega
  | succ b ih =>
    rw [Nat.succ_mul] at ht hg
    have h₁ := P.duration_mono (hu.trans hr)
    have h₂ := P.drop_mono hq.le
    let p := q-P.drop q
    by_cases hc : ∃ j ≤ P.duration q, shortcut^[j] (shortcut^[t] n) ≤ 2^p
    · let j := Nat.find hc
      have hj : j ≤ P.duration q := (Nat.find_spec hc).1
      have hj' : shortcut^[j] (shortcut^[t] n) ≤ 2^p := (Nat.find_spec hc).2
      have hp : ∀ i < j, 2^p < shortcut^[i] (shortcut^[t] n) :=
        fun i hi => lt_of_not_ge fun h => Nat.find_min hc hi ⟨by omega, h⟩
      obtain ⟨s', ha'⟩ := advance P (p := p) (by omega) rfl hj hp ha
      rw [← iterate_add_apply, Nat.add_comm j t] at hj' ha'
      have hl : R < p := by
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          ((hm (t+j) (by omega)).trans_le hj')
      exact ih hl (by omega) (by omega) (by omega) hj' ha'
    · have hb : shortcut^[t] n ∈ blocked P q := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, hv⟩, ?_⟩
        · exact (Nat.pow_pos (by decide : 0 < 2) (n := R)).trans (hm t (by omega))
        · exact fun j hj => lt_of_not_ge fun h => hc ⟨j,hj,h⟩
      exact mem_biUnion.mpr ⟨q, mem_Ioc.mpr ⟨hq,hu.trans hr⟩,
        mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨hu,hr⟩,
          mem_biUnion.mpr ⟨t, mem_range.mpr (by omega),
            mem_biUnion.mpr ⟨shortcut^[t] n, hb, mem_filter.mpr ⟨hn, s, ha⟩⟩⟩⟩⟩

private theorem initial {R Q n : ℕ} (hR : 10000000 ≤ R) (hQ : Q ≤ P.liftRank R)
    (hn : n ≤ 2^Q) (hm : Descent.Avoids R (P.budget R) n) :
    n ∈ spoiled P R Q := by
  obtain ⟨b,hb,hg⟩ := P.rounds R hR Q hQ
  have hex : ∃ i : ℕ, n ≤ 2^i := ⟨Q,hn⟩
  let r := Nat.find hex
  have hr : r ≤ Q := Nat.find_min' hex hn
  have hu : n ≤ 2^r := Nat.find_spec hex
  have hl : R < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((hm 0 (by omega)).trans_le hu)
  have hx : n ∈ octave r := mem_Ioc.mpr
    ⟨lt_of_not_ge (Nat.find_min hex (by change r-1 < r; omega)),hu⟩
  exact route P hR hx hr hm b (t := 0) (s := 0) hl le_rfl (by omega) (by omega)
    hu (by simp [Near])

theorem lowerBad_subset {R Q : ℕ} (hR : 10000000 ≤ R) (hQ : Q ≤ P.liftRank R) :
    lowerBad P R Q ⊆ spoiled P R Q := by
  intro n hn
  obtain ⟨hn,hm⟩ := mem_filter.mp hn
  exact initial P hR hQ (mem_Icc.mp hn).2 hm

end Collatz.Barrier.Plan
