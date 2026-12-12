import Collatz.PhaseRow
import Collatz.PhaseGrid

/-!
# Two independent phase shifts

For a start 2n, one step goes to n. A start 2n+1 goes to 3n+2
while adding an odd input. Replacing either row by the full interval
is justified by balanced mergers. The resulting dilation identities
become invariances on passing to whole periods.
-/

namespace Collatz.Phase

open Passage

def Dilation (F : Table) (u a b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i z j k,
    |avg (u*N) (F i z (j+a) k) - avg N (F i z j (k+b))| ≤ ε

variable {B d e a b : ℕ} {F : Table}

theorem Family.double (hf : Family B d e a b F) : Dilation F 2 1 0 := by
  intro ε he
  obtain ⟨N₀,h₀⟩ := row_flat B d e a b 2 (by decide) (ε/2) (by positivity)
  obtain ⟨N₁,h₁⟩ := hf.close a (ε/2) (by positivity)
  refine ⟨N₀+N₁,?_⟩
  intro N hN i z j k
  refine (abs_sub_le _ (avg N (F i (z+a) j k)) _).trans
    ((add_le_add ?_ (h₁ N (by omega) i z j k)).trans_eq (add_halves ε))
  apply h₀ N (by omega) F hf i z (j+1) k 0 (by decide) _ (hf.bound _ _ _ _)
  obtain ⟨S,hS,hs⟩ := hf.step i
  obtain ⟨U,hU,hu⟩ := sparse_sample S hS 0
  refine ⟨U,hU,?_⟩
  intro n hn
  simpa only [Nat.mul_mod_right, mul_zero, add_zero, shortcut_even] using
    (hs (2*n) (hu n hn) z j k).symm

theorem Family.triple (hf : Family B d e a b F) : Dilation F 3 0 1 := by
  intro ε he
  obtain ⟨N₀,h₀⟩ := row_flat B d e a b 3 (by decide) (ε/4) (by positivity)
  obtain ⟨N₁,h₁⟩ := row_flat B d e a b 2 (by decide) (ε/4) (by positivity)
  obtain ⟨N₂,h₂⟩ := hf.double (ε/4) (by positivity)
  obtain ⟨N₃,h₃⟩ := hf.close (a+b) (ε/4) (by positivity)
  refine ⟨N₀+N₁+N₂+N₃,?_⟩
  intro N hN i z j k
  let g := fun n => F i z (j+1) (k+1) (2*n+1)
  have hg (n : ℕ) : g n ∈ Set.Icc (0:ℝ) 1 := hf.bound _ _ _ _ _
  obtain ⟨S,hS,hs⟩ := hf.step i
  obtain ⟨U,hU,hu⟩ := sparse_sample S hS 1
  have ha := h₀ N (by omega) F hf i (z+(a+b)) j k 2 (by decide) g hg ⟨U,hU,fun n hn => by
    simpa only [g, Nat.mul_add_mod, Nat.mod_eq_of_lt (show 1 < 2 by decide),
      mul_one, shortcut_odd] using hs (2*n+1) (hu n hn) z j k⟩
  have hb := h₁ N (by omega) F hf i z (j+1) (k+1) 1 (by decide) g hg ⟨∅,by simp,fun _ _ => rfl⟩
  have hc := h₂ N (by omega) i z j (k+1)
  have hd := h₃ (3*N) (by omega) i z j k
  simp only [Nat.add_zero, abs_le] at ha hb hc hd ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

theorem Dilation.pow {u x y : ℕ} (h : Dilation F u x y)
    (hu : 0 < u) (t : ℕ) : Dilation F (u^t) (t*x) (t*y) := by
  induction t with
  | zero =>
    intro ε he
    exact ⟨0,fun _ _ _ _ _ _ => by simpa using he.le⟩
  | succ t ih =>
    intro ε he
    obtain ⟨N₀,h₀⟩ := h (ε/2) (by positivity)
    obtain ⟨N₁,h₁⟩ := ih (ε/2) (by positivity)
    refine ⟨max N₀ N₁,?_⟩
    intro N hN i z j k
    obtain ⟨h₀',h₁'⟩ := max_le_iff.mp hN
    have hh := h₀ (u^t*N) (h₀'.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      i z (j+t*x) k
    have hi := h₁ N h₁' i z j (k+y)
    rw [add_right_comm k] at hi
    rw [pow_succ', mul_assoc, Nat.succ_mul, Nat.succ_mul, ← add_assoc, ← add_assoc]
    exact (abs_sub_le _ _ _).trans ((add_le_add hh hi).trans_eq (add_halves ε))

def Coordinate (F : Table) (f : ℕ → ℝ) : Prop :=
  ∃ i z j k, f = F i z j k

theorem Family.flat (hf : Family B d e a b F) (ε : ℝ) (heps : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ n, m ≤ 2*n →
      ∀ i z j k, |avg m (F i z j k) - avg n (F i z j k)| ≤ ε := by
  have hb : ∀ f, Coordinate F f → ∀ n, f n ∈ Set.Icc (0:ℝ) 1 := by
    rintro f ⟨i,z,j,k,rfl⟩
    exact hf.bound i z j k
  have h₂ : Stable (Coordinate F) (2^d) := by
    intro δ hδ
    obtain ⟨N₀,h₀⟩ := hf.double.pow (by decide) d δ hδ
    refine ⟨N₀,?_⟩
    rintro N hN f ⟨i,z,j,k,rfl⟩
    simpa only [mul_one,mul_zero,add_zero,hf.period] using h₀ N hN i z j k
  have h₃ : Stable (Coordinate F) (3^e) := by
    intro δ hδ
    obtain ⟨N₀,h₀⟩ := hf.triple.pow (by decide) e δ hδ
    refine ⟨N₀,?_⟩
    rintro N hN f ⟨i,z,j,k,rfl⟩
    simpa only [mul_one,mul_zero,add_zero,hf.period'] using h₀ N hN i z j k
  obtain ⟨N₀,h₀⟩ := grid_flat hf.steps hf.odds _ hb h₂ h₃ ε heps
  exact ⟨N₀,fun n hn m hm hmn i z j k => h₀ n hn m hm hmn _ ⟨i,z,j,k,rfl⟩⟩

end Collatz.Phase
