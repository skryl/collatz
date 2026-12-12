import Collatz.PhaseAtoms

/-!
# Phase residues under an arbitrary moving deadline

The two residue clocks and the deadline clock need not coincide.
The standard shortcut, odd and ordinary clocks are admissible.
Only the limiting mass under the deadline is used in this step.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean
open scoped Classical

def TimedJoint (P : ℕ → Prop) (c w u : ℕ → ℕ) : Prop :=
  ∀ (L : ℕ → ℕ) {h : ℝ},
    Tendsto (fun N => (count (fun n => P n ∧ u n ≤ L N) N : ℝ)/N) atTop (𝓝 h) →
    ∀ {d e : ℕ}, 0 < d → 0 < e → ∀ j k : ℕ → ℕ,
    Tendsto (fun N => (count (fun n => (P n ∧ u n ≤ L N) ∧
      c n ≡ j N [MOD d] ∧ w n ≡ k N [MOD e]) N : ℝ)/N) atTop (𝓝 (h/(d*e)))

theorem timed_of_steps {P : ℕ → Prop} {h : ℝ} {u : ℕ → ℕ} (hu : Uniform P u h)
    (c w : ℕ → ℕ) (B a b : ℕ) (hi : ∀ n ≥ B, P n ↔ P (shortcut n))
    (hc : ∀ n ≥ B, P n → c n = c (shortcut n) + 1)
    (hw : ∀ n ≥ B, P n → w n = w (shortcut n) + n%2)
    (ht : ∀ n ≥ B, P n → u n = u (shortcut n) + (a+b*(n%2))) :
    TimedJoint P c w u := by
  intro L l hl d e hd he j k
  let A := fun i n => P n ∧ u n ≤ L i
  let F := fun i z r s n => (P n ∧ u n + z ≤ L i) ∧ c n ≡ r [MOD d] ∧ w n ≡ s [MOD e]
  refine gated_count (B := B) (a := a) (b := b) hd he A F ?_ ?_ ?_ ?_ ?_ hl j k
  · intro i z r s n hn
    unfold F
    simp only [← hi n hn, and_assoc]
    rw [and_congr_right_iff]
    intro hp
    rw [hc n hn hp, hw n hn hp,ht n hn hp,add_assoc,add_comm (a+b*(n%2)) z,
      Nat.ModEq.add_iff_right (Nat.ModEq.refl 1),Nat.ModEq.add_iff_right (Nat.ModEq.refl (n%2))]
  · intro i z r s n
    simp [F,Nat.ModEq]
  · intro i z r s n
    simp [F,Nat.ModEq]
  · intro t ε hε
    obtain ⟨N₀,h₀⟩ := hu.boundary t ε hε
    refine ⟨N₀, ?_⟩
    intro N hn i z r s
    let Q := fun n => P n ∧ c n ≡ r [MOD d] ∧ w n ≡ s [MOD e]
    have H (x : ℕ) : F i x r s = fun n => Q n ∧ u n+x ≤ L i := by
      funext n
      simp only [F,Q]
      apply propext
      tauto
    rw [H,H]
    simpa only [add_assoc] using h₀ N hn (L i) z Q (fun _ hQ => hQ.1)
  · intro i n _
    refine (sum_congr rfl ?_).trans (split_flag (A i) n (c n) hd)
    intro r _
    rw [sum_eq_single_of_mem (w n%e) (mem_range.mpr (Nat.mod_lt _ he))]
    · by_cases hQ : 0 < n ∧ (P n ∧ u n ≤ L i) ∧ c n%d = r%d <;> simp [F,A,flag,Nat.ModEq,hQ]
    · intro s hs hs'
      have hn : ¬ w n ≡ s [MOD e] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (mem_range.mp hs)]
        exact Ne.symm hs'
      simp [flag,F,hn]

theorem shortcut_timed_joint (t : ℕ) :
    TimedJoint (ReachesShortcut t) (shortcutVisit t) (oddVisit t) (shortcutVisit t) := by
  obtain ⟨_,_,hp⟩ := density (ReachesShortcut t) (t+1)
    (fun n hn => (reachesShortcut_step t n (by omega)).symm)
  exact timed_of_steps (Joint.fst (shortcut_joint hp)) _ _ (t+1) 1 0
    (fun n hn => reachesShortcut_step _ _ (by omega))
    (fun n hn => shortcutVisit_step _ _ hn)
    (fun n hn => oddVisit_step _ _ hn)
    (fun n hn => by simpa using shortcutVisit_step t n hn)

theorem odd_timed_joint (t : ℕ) :
    TimedJoint (ReachesShortcut t) (shortcutVisit t) (oddVisit t) (oddVisit t) := by
  obtain ⟨_,_,hp⟩ := density (ReachesShortcut t) (t+1)
    (fun n hn => (reachesShortcut_step t n (by omega)).symm)
  exact timed_of_steps (Joint.snd (shortcut_joint hp)) _ _ (t+1) 0 1
    (fun n hn => reachesShortcut_step _ _ (by omega))
    (fun n hn => shortcutVisit_step _ _ hn)
    (fun n hn => oddVisit_step _ _ hn)
    (fun n hn => by simpa using oddVisit_step t n hn)

theorem ordinary_timed_joint (t : ℕ) :
    TimedJoint (ReachesTarget t) (evenDepartures t) (oddDepartures t) (visit t) := by
  obtain ⟨_,_,hp⟩ := target_density t
  exact timed_of_steps (ordinary_uniform hp) _ _ (t+1) 1 1
    (fun n hn => reachesTarget_step _ _ hn)
    (fun _ hn => even_step hn) (fun _ hn => odd_step hn)
    (fun n hn => by simpa [add_assoc] using visit_step t n hn)

end Collatz.Phase
