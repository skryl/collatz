import Collatz.PhaseOrdinaryEnergy
import Collatz.PhaseRepeat

/-! # Comparing a shortcut deadline and three consecutive ordinary states -/

namespace Collatz.Phase

open Finset Function

def Trio (k l n : ℕ) : Prop := shortcut^[k] n = collatz^[l] n ∨
  shortcut^[k] n = collatz^[l+1] n ∨ shortcut^[k] n = collatz^[l+2] n

private theorem count_disjoint (P Q : ℕ → Prop) (N : ℕ)
    (h : ∀ n, 0 < n → P n → Q n → False) :
    count (fun n => P n ∨ Q n) N = count P N + count Q N := by
  have hu : anchors (fun n => P n ∨ Q n) N = anchors P N ∪ anchors Q N := by
    ext n
    simp only [mem_anchors,mem_union]
    tauto
  rw [count,hu,card_union_of_disjoint]
  · rfl
  apply disjoint_left.mpr
  intro n hn hm
  obtain ⟨hp,_,hx⟩ := mem_anchors.mp hn
  exact h n hp hx (mem_anchors.mp hm).2.2

private theorem distinct {n : ℕ} (hn : 0 < n) : n ≠ collatz n ∧ n ≠ collatz (collatz n) := by
  unfold collatz
  split_ifs <;> omega

theorem trio_count (N k l : ℕ) :
    count (Trio k l) N =
      count (fun n => shortcut^[k] n = collatz^[l] n) N +
      count (fun n => shortcut^[k] n = collatz^[l+1] n) N +
      count (fun n => shortcut^[k] n = collatz^[l+2] n) N := by
  unfold Trio
  rw [Nat.add_assoc,count_disjoint _ _ N, count_disjoint _ _ N]
  · intro n hn h₁ h₂
    rw [iterate_succ_apply', ← h₁] at h₂
    exact (distinct (Bias.iter_pos hn k)).1 h₂
  intro n hn h
  have hu := distinct (Bias.iter_pos hn k)
  rintro (h₁|h₂)
  · rw [iterate_succ_apply', ← h] at h₁
    exact hu.1 h₁
  rw [iterate_succ_apply', iterate_succ_apply', ← h] at h₂
  exact hu.2 h₂

private theorem along (l n : ℕ) :
    ∃ i ≤ l, shortcut^[i] n = collatz^[l] n ∨
      ((collatz^[l] n)%2 = 0 ∧ shortcut^[i] n = collatz (collatz^[l] n)) := by
  induction l with
  | zero => exact ⟨0,le_rfl,Or.inl rfl⟩
  | succ l ih =>
    rw [iterate_succ_apply']
    obtain ⟨i,hi,h|h⟩ := ih
    · refine ⟨i+1,by omega,?_⟩
      rw [iterate_succ_apply',h]
      generalize collatz^[l] n = x
      by_cases h : x%2 = 0
      · exact Or.inl (by simp [shortcut,collatz,h])
      exact Or.inr ⟨by rw [collatz,ite_eq_right h]; omega,shortcut_eq_two_steps h⟩
    exact ⟨i,by omega,.inl h.2⟩

theorem trio_repeat (N k l n : ℕ) (h : l+3 ≤ k) (he : Trio k l n) (hb : 2*k ≤ N) :
    Repeated N n := by
  have hx : ∃ j < k, shortcut^[k] n = collatz^[j] n := by
    rcases he with h₁|h₂|h₃
    · exact ⟨l,by omega,h₁⟩
    · exact ⟨l+1,by omega,h₂⟩
    exact ⟨l+2,by omega,h₃⟩
  obtain ⟨j,hj,hu⟩ := hx
  obtain ⟨i,hi,ha|⟨ha,he⟩⟩ := along j n
  · exact ⟨i,by omega,k,by omega,by omega,ha.trans hu.symm⟩
  refine ⟨i,by omega,k+1,by omega,by omega,?_⟩
  rw [iterate_succ_apply',hu,he]
  exact (show shortcut (collatz^[j] n) = collatz (collatz^[j] n) by
    rw [shortcut,ite_eq_left ha,collatz,ite_eq_left ha]).symm

end Collatz.Phase
