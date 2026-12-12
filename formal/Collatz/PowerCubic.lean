import Collatz.PowerScale

/-!
# Finite power-list criteria for cubic samples
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- It suffices to save any rate above the one prescribed by the
constant R from the dyadic theorem. The choices within each band may
vary with the anchor. The deadline must be common to the whole sample. -/
theorem rate_iff {Q R : ℕ} (hl : ListLower Q R)
    {a b : ℝ} {J h p : ℕ → ℕ} {s : ℕ → ℕ → List ℕ}
    (hs : ∀ m, Admissible (J m) (2^h m) (s m))
    (hne : ∀ m b, 1 ≤ b → s m b ≠ [])
    (hw : Scale (fun m => widthBits (J m) (h m)) a) (hb : (R:ℝ)*a^2 < b)
    (hp : ∀ᶠ m : ℕ in atTop, b*m ≤ p m) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
      2^(p m) * failures k (s m) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  constructor
  · intro hsmall
    by_contra hf
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hl.cubic hf hw hb).and hp)
    obtain ⟨m,hm,k,hk⟩ := hsmall N
    obtain ⟨hg,hp'⟩ := hN m hm
    exact hk.not_ge (hg _ hp' _ (hs m) k)
  · intro hc N
    obtain ⟨k,hk⟩ := failures_zero hc (s N) (2^(N^3)) ((hs N).pos (hne N))
    exact ⟨N,le_rfl,k,by rw [hk,mul_zero]; positivity⟩

/-- The fixed factor 2^m works for all subquadratic depth and log-band
schedules. In particular it does not require the dyadic constant as input. -/
theorem small_iff {J h : ℕ → ℕ} {s : ℕ → ℕ → List ℕ}
    (hs : ∀ m, Admissible (J m) (2^h m) (s m))
    (hne : ∀ m b, 1 ≤ b → s m b ≠ [])
    (hJ : Scale J 0) (hh : Scale h 0) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
      2^m * failures k (s m) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  obtain ⟨Q,R,_,_,hl⟩ := list_constants
  exact rate_iff (b := 1) (p := id) hl hs hne (small_scale hJ hh) (by simp)
    (Eventually.of_forall fun _ => by simp)

/-- The width coefficient for the full list is less than 0.05683163.
The sufficient coefficient of R in the exponent is its squared upper
bound rounded up to eight decimal places. -/
theorem cubic_rate {Q R : ℕ} (hR : 0 < R) (hl : ListLower Q R)
    {s : ℕ → List ℕ} (hs : ∀ m, ∀ j ∈ s m, j ≤ m^2) (hne : ∀ m, s m ≠ []) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ, 2^(1 + 322984*R*m/100000000) *
      tally k (s m) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  obtain ⟨κ,hκ₀,_,he,_⟩ := worst_endpoint
  have hκ : 1 < κ := lt_trans (by norm_num : (1:ℝ)<8/5) hκ₀
  have hb : (R:ℝ)*(κ-Clock.alpha)^2 < R*0.00322984 := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    obtain ⟨h₁,h₂⟩ := cost_bounds hκ he
    nlinarith
  have hp : ∀ᶠ m : ℕ in atTop,
      (R:ℝ)*0.00322984*m ≤ ((1 + 322984*R*m/100000000 : ℕ):ℝ) := by
    filter_upwards with m
    have h₀ : 322984*R*m ≤ (1+322984*R*m/100000000)*100000000 := by omega
    have h₁ : (322984:ℝ)*R*m ≤ ((1 + 322984*R*m/100000000 : ℕ):ℝ)*100000000 :=
      by exact_mod_cast h₀
    linarith only [h₁]
  have hr := rate_iff (p := fun m => 1+322984*R*m/100000000)
    (J := fun m => m^2) (h := fun _ => 0) (s := fun m b => (s m).map fun j => unit j b)
    hl (fun m => (by simpa only [pow_zero] using plain_admissible (hs m)))
    (fun m _ _ => by simpa using hne m) (full_scale hκ he) hb hp
  simpa only [failures_map] using hr

/-- No unspecified constants in this version. The multiplier
coefficient is allowed to grow. -/
theorem cubic_list_iff {s : ℕ → List ℕ}
    (hs : ∀ m, ∀ j ∈ s m, j ≤ m^2) (hne : ∀ m, s m ≠ []) :
    (∀ a : ℕ, 1 ≤ a → ∃ m k : ℕ, a ≤ m ∧
      2^(a*m) * tally k (s m) (2^(m^3)) < 2^(m^3)) ↔ Conjecture := by
  constructor
  · intro h
    obtain ⟨Q,R,_,hR,hl⟩ := list_constants
    apply (cubic_rate hR hl hs hne).mp
    intro N
    obtain ⟨m,k,hm,hgap⟩ := h (R+N+1) (by omega)
    have hpen : 1+322984*R*m/100000000 ≤ (R+N+1)*m := by
      rw [add_mul,add_mul,one_mul]
      rw [Nat.mul_assoc]
      omega
    exact ⟨m,by omega,k,lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hpen)) hgap⟩
  · intro hc a _
    obtain ⟨k,hk⟩ := failures_zero hc (fun b => (s a).map fun j => unit j b)
      (2^(a^3)) ((plain_admissible (hs a)).pos fun _ _ => by simpa using hne a)
    rw [failures_map] at hk
    exact ⟨a,k,le_rfl,by rw [hk,mul_zero]; positivity⟩

def cubic (m k : ℕ) := tally k (List.range (m^2+1)) (2^(m^3))

theorem cubic_iff :
    (∀ a : ℕ, 1 ≤ a → ∃ m k : ℕ, a ≤ m ∧ 2^(a*m) * cubic m k < 2^(m^3)) ↔
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 :=
  cubic_list_iff (s := fun m => List.range (m^2+1))
    (fun _ _ hj => Nat.le_of_lt_succ (List.mem_range.mp hj)) (by simp)

example : cubic 1 0 = 2 := by decide +kernel
example : cubic 1 64 = 0 := by decide +kernel

/-- An explicit improvement of the dyadic constant that would give the
paper multiplier on the full list. This hypothesis is additional. -/
theorem fixed_of_constant {Q R : ℕ} (hl : ListLower Q R) (hr : R ≤ 309) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ, 2^m * cubic m k < 2^(m^3)) ↔ Conjecture := by
  obtain ⟨κ,hκ₀,_,he,_⟩ := worst_endpoint
  have hκ : 1 < κ := lt_trans (by norm_num : (1:ℝ)<8/5) hκ₀
  have hb : (R:ℝ)*(κ-Clock.alpha)^2 < 1 := by
    obtain ⟨h₁,h₂⟩ := cost_bounds hκ he
    have hu : (R:ℝ) ≤ 309 := by exact_mod_cast hr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    nlinarith
  have hr' := rate_iff (p := id) (J := fun m => m^2) (h := fun _ => 0)
    (s := fun m b => (List.range (m^2+1)).map fun j => unit j b) hl
    (fun m => by
      rw [pow_zero]
      exact plain_admissible fun _ hj => Nat.le_of_lt_succ (List.mem_range.mp hj))
    (by simp) (full_scale hκ he) hb (Eventually.of_forall fun _ => by simp)
  simpa only [failures_map,id_eq,cubic] using hr'

/-- Direct formal statement for a subquadratic index cutoff with a
fixed multiplier. No unknown constant occurs in this statement. -/
theorem small_list_iff {J : ℕ → ℕ} (hJ : Scale J 0) :
    (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
      2^m * tally k (List.range (J m+1)) (2^(m^3)) < 2^(m^3)) ↔
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 := by
  have hr := small_iff (J := J) (h := fun _ => 0)
    (s := fun m b => (List.range (J m+1)).map fun j => unit j b)
    (fun m => by
      rw [pow_zero]
      exact plain_admissible fun _ hj => Nat.le_of_lt_succ (List.mem_range.mp hj))
    (by simp) hJ (fixed_scale 0)
  simpa only [failures_map,Conjecture] using hr

end Collatz.PowerList
