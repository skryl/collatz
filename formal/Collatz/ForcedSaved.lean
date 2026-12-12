import Collatz.ForcedEnvelope

/-!
# Saving time at prescribed ternary residues
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

private theorem drop_last {n s x : ℕ} (h : Within (n+1) s x) :
    0 < s ∧ Within n (s-1) x := by
  induction n generalizing x s with
  | zero =>
    have hx : x%3 ≠ 0 := within_unit h
    obtain ⟨a,z,ha,hs,_,_⟩ := h
    exact ⟨by omega,hx⟩
  | succ n ih =>
    obtain ⟨a,z,ha,hs,he,hz⟩ := h
    obtain ⟨hb,ht⟩ := ih hz
    refine ⟨by omega,a,z,ha,by omega,he,?_⟩
    rwa [show s-1-a=s-a-1 by omega]

theorem cost_strict (n : ℕ) : worst n + 1 ≤ worst (n+1) := by
  have hp := (drop_last (covers_worst (n+1) 1 (by decide))).1
  have : worst n ≤ worst (n+1)-1 :=
    worst_le fun y hy => (drop_last (covers_worst (n+1) y hy)).2
  omega

private theorem forced_four {x z e : ℕ} (hx : x % 9 = 7) (hz : z%3 ≠ 0)
    (he : 0 < e) (ha : 2^e*x = 3*z+1) : 4 ≤ e := by
  by_contra! h
  interval_cases e <;> norm_num at ha <;> omega

theorem cost_one : worst 1 = 4 := by
  have h := worst_le_four 1
  obtain ⟨e,z,he,ht,ha,hz⟩ := covers_worst 1 7 (by decide)
  have := forced_four (by decide : 7%9=7) (within_unit hz) he ha
  omega

theorem cost_lower {n : ℕ} (hn : 1 ≤ n) : n+3 ≤ worst n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [cost_one]
    | succ j =>
      have := cost_strict (j+1)
      exact (Nat.succ_le_succ (ih (by omega))).trans this

private theorem reserve {n s z : ℕ} (hn : 1 ≤ n) (hs : s = 2 ∨ s = 3)
    (hz : z%9 = 2^s*7%9) : Within n (worst n - s) z := by
  have hu : z%3 ≠ 0 := by rcases hs with rfl|rfl <;> norm_num at hz <;> omega
  obtain ⟨y,_,hy,hm⟩ := large_unit hu n s 0
  have hh : 2^s*y ≡ z [MOD 9] :=
    hm.of_dvd (show 3^2 ∣ 3^(n+1) from pow_dvd_pow 3 (by omega))
  have h₇ : y%9=7 := by
    change 2^s*y%9 = z%9 at hh
    rcases hs with rfl|rfl <;> norm_num at hz hh <;> omega
  apply table_transfer hm.symm
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,x,ha,ht,he,hx⟩ := covers_worst (n+1) y hy
    have hb := forced_four h₇ (within_unit hx) ha he
    refine ⟨a-s,x,by omega,by omega,?_,?_⟩
    · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : s ≤ a)]
      exact he
    · rwa [show worst (n+1)-s-(a-s) = worst (n+1)-a by omega]

theorem save_two {n z : ℕ} (hn : 1 ≤ n) (hz : z%9=1) :
    Within n (worst n - 2) z := reserve hn (Or.inl rfl) hz

theorem save_three {n z : ℕ} (hn : 1 ≤ n) (hz : z%9=2) :
    Within n (worst n - 3) z := reserve hn (Or.inr rfl) hz

/-- Of a pair z, 2z+1, at least one gains three steps. -/
theorem paired_two {n z : ℕ} (hn : 1 ≤ n) (hz : z%3=2) :
    Within n (worst n-3) z ∨ Within n (worst n-3) (2*z+1) := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    rcases (show z%9=2 ∨ z%9=5 ∨ z%9=8 by omega) with h|h|h
    · exact Or.inl (save_three hn h)
    · exact Or.inr (save_three hn (by omega))
    let u := (2*z-1)/3
    have hu : u%3=2 := by unfold u; omega
    have hp := cost_lower hn
    have he : 2*z=3*u+1 := by unfold u; omega
    by_cases hn' : n = 0
    · subst n
      exact Or.inl ⟨1,u,by decide,by omega,he,show u%3 ≠ 0 by omega⟩
    have hs := cost_strict n
    rcases ih (by omega) hu with h₁ | h₂
    · exact Or.inl ⟨1,u,by decide,by omega,he,h₁.mono (by omega)⟩
    · exact Or.inr ⟨1,2*u+1,by decide,by omega,by norm_num; omega,h₂.mono (by omega)⟩

/-- Of a pair z, 4z+1, one gains at least one step, even accounting
for a two-step charge on the second choice. -/
theorem paired_one {n z : ℕ} (hn : 1 ≤ n) (hz : z%3=1) :
    Within n (worst n-1) z ∨ Within n (worst n-3) (4*z+1) := by
  rcases (show z%9=1 ∨ z%9=7 ∨ z%9=4 by omega) with h|h|h
  · exact Or.inl ((save_two hn h).mono (by omega))
  · exact Or.inr (save_three hn (by omega))
  let u := (4*z-1)/3
  have hu : u%3=2 := by unfold u; omega
  have he : 4*z=3*u+1 := by unfold u; omega
  have hp := cost_lower hn
  cases n with
  | zero => omega
  | succ n =>
    by_cases hn' : n = 0
    · subst n
      exact Or.inl ⟨2,u,by decide,by omega,he,show u%3 ≠ 0 by omega⟩
    have hs := cost_strict n
    have ht := cost_lower (by omega : 1 ≤ n)
    rcases paired_two (by omega : 1 ≤ n) hu with h₁ | h₂
    · exact Or.inl ⟨2,u,by decide,by omega,he,h₁.mono (by omega)⟩
    · exact Or.inr ⟨1,2*u+1,by decide,by omega,by norm_num; omega,h₂.mono (by omega)⟩

/-- Except for the first step, increasing the odd count by one
costs at most three extra binary digits, uniformly in the target. -/
theorem cost_three {n : ℕ} (hn : 1 ≤ n) : worst (n+1) ≤ worst n + 3 := by
  apply worst_le
  intro x hx
  have hp := cost_lower hn
  have small : ∀ a z : ℕ, 0 < a → a ≤ 3 → 2^a*x=3*z+1 → z%3 ≠ 0 →
      Within (n+1) (worst n+3) x :=
    fun a z ha ht he hz => ⟨a,z,ha,by omega,he,(covers_worst n z hz).mono (by omega)⟩
  rcases (show x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 by omega) with h|h|h|h|h|h
  · exact small 2 (12*(x/9)+1) (by decide) (by decide) (by norm_num; omega) (by omega)
  · exact small 1 (6*(x/9)+1) (by decide) (by decide) (by norm_num; omega) (by omega)
  · exact small 2 (12*(x/9)+5) (by decide) (by decide) (by norm_num; omega) (by omega)
  · exact small 3 (24*(x/9)+13) (by decide) (by decide) (by norm_num; omega) (by omega)
  · let z := 48*(x/9)+37
    have he : 16*x=3*z+1 := by unfold z; omega
    rcases paired_one hn (show z%3=1 by unfold z; omega) with h₁|h₂
    · exact ⟨4,z,by decide,by omega,he,h₁.mono (by omega)⟩
    · exact ⟨6,4*z+1,by decide,by omega,by norm_num; omega,h₂.mono (by omega)⟩
  · exact small 1 (6*(x/9)+5) (by decide) (by decide) (by norm_num; omega) (by omega)

end Collatz.Carry.Forced
