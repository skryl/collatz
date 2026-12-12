import Collatz.StrongEmpiricalClock

/-!
# Joint deadline approximation for the last odd branches

Each branch may use its own deadline and its own choice of clock.
The error is summed over all branches after taking the power p.
-/

namespace Collatz.Barrier.Strong

open Finset Filter Topology Collatz.Mean Collatz.Branch Collatz.Clock
open scoped Classical

inductive Mode where
  | ordinary | compressed | odd

namespace Mode

def left : Mode → ℝ
  | .odd => 0
  | _ => 1

def right : Mode → ℝ
  | .compressed => 0
  | _ => 1

def seen : Mode → ℕ → ℕ → ℕ → Prop
  | .ordinary, i, k => Deadline.By k (root i)
  | .compressed, i, k => ShortcutBy (root i) k
  | .odd, i, k => OddBy (root i) k

theorem tracks (c : Mode) (i : ℕ) :
    ∃ R s, Tracks R c.left c.right (Member i) s (c.seen i) := by
  have hp : 0 < root i := by have := root_le i; omega
  cases c with
  | ordinary =>
    rw [show Member i = ReachesTarget (root i) by
      exact funext fun n => propext (odd_visits (root_odd i) n).symm]
    exact ⟨_, _, ordinary_tracks hp⟩
  | compressed => exact ⟨_, _, shortcut_tracks hp⟩
  | odd => exact ⟨_, _, odd_tracks hp⟩

theorem positive (c : Mode) : 0 < rate c.left c.right :=
  div_pos (by cases c <;> norm_num [left,right]) drift_pos

noncomputable def error (c : Mode) (p : ℝ) (a : ℕ → ℝ) (N : ℕ) (k : ℕ → ℕ) (i : ℕ) :=
  |(count (c.seen i (k i)) N:ℝ)/N -
    a i * gaussian c.left c.right (displacement c.left c.right N (k i))|^p

theorem uniform (c : Mode) (h : Rate)
    {p : ℝ} (hp : 9496845/10000000 ≤ p) (hl : p < 1)
    {a : ℕ → ℝ} (hd : ∀ i, HasDensity (Member i) (a i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, Summable (c.error p a N k) ∧ (∑' i, c.error p a N k i) < ε :=
  terminal_ledger.uniform_clock h hp hl hd (terminal_power_sum_of_order h hp hl hd)
    (u := fun _ => c.left) (v := fun _ => c.right) (E := c.seen)
    (fun _ => c.positive) c.tracks he

end Mode

theorem terminal_clocks (h : Rate)
    {p : ℝ} (hp : 9496845/10000000 ≤ p) (hl : p < 1)
    {a : ℕ → ℝ} (hd : ∀ i, HasDensity (Member i) (a i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ c : ℕ → Mode, ∀ k : ℕ → ℕ,
      Summable (fun i => (c i).error p a N k i) ∧
      (∑' i, (c i).error p a N k i) < ε := by
  have hd' : 0 < ε/3 := by positivity
  filter_upwards [Mode.ordinary.uniform h hp hl hd hd',
    Mode.compressed.uniform h hp hl hd hd',Mode.odd.uniform h hp hl hd hd'] with N h₁ h₂ h₃ c k
  let F := fun (e : Mode) i => e.error p a N k i
  obtain ⟨ha,ha'⟩ := h₁ k
  obtain ⟨hb,hb'⟩ := h₂ k
  obtain ⟨hc,hc'⟩ := h₃ k
  have ht : Summable (fun i => F .ordinary i + F .compressed i + F .odd i) :=
    (ha.add hb).add hc
  have h₀ (e : Mode) (i : ℕ) : 0 ≤ F e i := by unfold F Mode.error; positivity
  have hu (i : ℕ) : F (c i) i ≤ F .ordinary i + F .compressed i + F .odd i := by
    cases c i <;> linarith only [h₀ .ordinary i, h₀ .compressed i, h₀ .odd i]
  have hh := Summable.of_nonneg_of_le (fun i => h₀ (c i) i) hu ht
  refine ⟨hh,lt_of_le_of_lt (hh.tsum_le_tsum hu ht) ?_⟩
  unfold F
  rw [(ha.add hb).tsum_add hc,ha.tsum_add hb]
  linarith only [ha',hb',hc']

end Collatz.Barrier.Strong
