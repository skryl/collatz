import Collatz.CarryPath
import Collatz.ClockVisits

/-!
# Exact first visits on the inverse path from five

Each positive inverse label adds its value on the shortcut clock and
one odd departure. The only root-specific calculation is 3·5+1=16.
-/

namespace Collatz.Carry

open Clock

private theorem doubled_visits {x : ℕ} (hx : 0 < x) (h : ReachesShortcut 1 x) (e : ℕ) :
    ReachesShortcut 1 (2^e * x) ∧
    shortcutVisit 1 (2^e * x) = shortcutVisit 1 x + e ∧
    oddVisit 1 (2^e * x) = oddVisit 1 x := by
  induction e with
  | zero => simp [h]
  | succ e ih =>
    have hp : 0 < 2^e * x := by positivity
    rw [pow_succ', mul_assoc]
    have hstep : shortcut (2 * (2^e*x)) = 2^e*x := by simp [shortcut]
    have hn : 1 < 2 * (2^e*x) := by omega
    have hr := (reachesShortcut_step _ _ hn.ne').mpr (hstep.symm ▸ ih.1)
    refine ⟨hr, ?_, ?_⟩
    · rw [shortcutVisit_step _ _ hn hr, hstep, ih.2.1, add_assoc]
    · rw [oddVisit_step _ _ hn hr, hstep, ih.2.2]
      simp

theorem extend_visits {x y e : ℕ} (hx : 0 < x) (hy : 1 < y)
    (ho : y%2 = 1) (he : 0 < e) (heq : 2^e * x = 3*y+1) (h : ReachesShortcut 1 x) :
    ReachesShortcut 1 y ∧ shortcutVisit 1 y = shortcutVisit 1 x + e ∧
      oddVisit 1 y = oddVisit 1 x + 1 := by
  cases e with
  | zero => omega
  | succ e =>
    have hstep : shortcut y = 2^e*x := by
      rw [shortcut, ite_eq_right (by omega), ← heq, pow_succ', mul_assoc]
      simp
    obtain ⟨hr, hs, hd⟩ := doubled_visits hx h e
    have hy' := (reachesShortcut_step _ _ hy.ne').mpr (hstep.symm ▸ hr)
    refine ⟨hy', ?_, ?_⟩
    · rw [shortcutVisit_step _ _ hy hy', hstep, hs, add_assoc]
    · rw [oddVisit_step _ _ hy hy', hstep, hd, ho]

namespace Path

theorem odd (p : Path) (h : p.x 0 = 5) (n : ℕ) : p.x n % 2 = 1 := by
  cases n with
  | zero => rw [h]
  | succ n =>
    have he := p.step n
    obtain ⟨e, hne⟩ := Nat.exists_eq_succ_of_ne_zero (p.pos n).ne'
    rw [hne, pow_succ', mul_assoc] at he
    omega

theorem one_lt (p : Path) (h : p.x 0 = 5) (n : ℕ) : 1 < p.x n := by
  induction n with
  | zero => rw [h]; decide
  | succ n ih =>
    have he := p.step n
    have hm := Nat.mul_le_mul_right (p.x n) (Nat.le_self_pow (p.pos n).ne' 2)
    have ho := p.odd h n
    omega

theorem first_times (p : Path) (h : p.x 0 = 5) (n : ℕ) :
    ReachesShortcut 1 (p.x n) ∧ shortcutVisit 1 (p.x n) = p.total n + 4 ∧
    oddVisit 1 (p.x n) = n + 1 := by
  induction n with
  | zero =>
    rw [h, p.zero]
    have hb := extend_visits (x := 1) (y := 5) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0, rfl⟩
    simpa using hb
  | succ n ih =>
    obtain ⟨hr, hs, hd⟩ := extend_visits (p.x_pos n) (p.one_lt h (n+1))
      (p.odd h (n+1)) (p.pos n) (p.step n) ih.1
    rw [p.succ]
    exact ⟨hr, by omega, by omega⟩

theorem hits (p : Path) (h : p.x 0 = 5) (n : ℕ) : ReachesTarget 1 (p.x n) :=
  (reachesTarget_iff_shortcut _ _ (by decide)).mpr (p.first_times h n).1

theorem shortcut_time (p : Path) (h : p.x 0 = 5) (n : ℕ) :
    shortcutVisit 1 (p.x n) = p.total n + 4 :=
  (p.first_times h n).2.1

theorem odd_time (p : Path) (h : p.x 0 = 5) (n : ℕ) :
    oddVisit 1 (p.x n) = n + 1 :=
  (p.first_times h n).2.2

theorem ordinary_time (p : Path) (h : p.x 0 = 5) (n : ℕ) :
    visit 1 (p.x n) = p.total n + n + 5 := by
  rw [visit_eq_shortcut_add_odd _ _ (by decide), p.shortcut_time h, p.odd_time h]
  omega

theorem inj (p : Path) (h : p.x 0 = 5) : Function.Injective p.x := by
  intro i j hij
  have hv := p.odd_time h i
  rw [hij, p.odd_time h] at hv
  omega

end Path

end Collatz.Carry
