import Collatz.ForcedSaved

/-!
# A finite inverse search at depth five and lower bounds on the budget
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- A bounded inverse search. Try one odd move if possible, then a doubling. -/
def path : ℕ → ℕ → ℕ → Bool
  | 0, n, y => decide (n = 0 ∧ y%3 ≠ 0)
  | _+1, 0, y => decide (y%3 ≠ 0)
  | t+1, n+1, y =>
    (decide (2*y%3 = 1) && path t n (2*y/3)) || path t (n+1) (2*y)

theorem path_sound {t n y : ℕ} (h : path t n y = true) : Within n t y := by
  induction t generalizing n y with
  | zero =>
    simp [path] at h
    rw [h.1]
    exact h.2
  | succ t ih =>
    cases n with
    | zero => simpa [path,Within] using h
    | succ n =>
      simp only [path,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ⟨ha,hx⟩ | hx
      · exact ⟨1,2*y/3,by decide,by omega,by norm_num; omega,by simpa using ih hx⟩
      · obtain ⟨e,z,he,ht,heq,hw⟩ := ih hx
        exact ⟨e+1,z,by omega,by omega,by rw [pow_succ,mul_assoc,heq],by simpa using hw⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem five_checked : ∀ z : Fin 729, z.val%3 ≠ 0 → path 14 5 z.val = true :=
  by decide +kernel

theorem cost_five : worst 5 ≤ 14 := by
  apply worst_le
  intro y hy
  have hu : y%729%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd y (show 3 ∣ 729 by decide)]
  have hh := path_sound (five_checked ⟨y%729,Nat.mod_lt _ (by decide)⟩ hu)
  exact table_transfer (Nat.mod_modEq y (3^(5+1))).symm hh

theorem cost_rate (N : ℕ) (hN : 1 ≤ N) : 1641794 * N < 1000000 * worst N := by
  obtain ⟨κ,hκ,_,he,_,hw,_⟩ := worst_endpoint
  have hr := (root_bounds (by linarith : 1 < κ) he).1.trans (hw N hN)
  have hx := (lt_div_iff₀ (by positivity : (0:ℝ) < N)).mp hr
  have he' : (111532:ℝ)*N < 67933*worst N := by linarith only [hx]
  have he'' : 111532*N < 67933*worst N := by exact_mod_cast he'
  omega

end Collatz.Carry.Forced
