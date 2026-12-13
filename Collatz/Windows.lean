import Collatz.Families
import Collatz.Supply

/-!
# Local synchronization, including the converse

A window has a fixed relative width. A uniform supply includes both
a location bound and a bound for the common ordinary clock.
-/

namespace Collatz

/-- The reference and every other form hit the target at the same time. -/
def FamilySupply (L x m : Nat) (a b : Nat → Nat) : Prop :=
  Supply x m (fun k t z =>
    steps t (x+m*k) = z ∧ ∀ i, i < L → steps t (b i+a i*k) = z)

theorem located_family (L x m : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) (hc : ∀ i, i < L → Compatible (a i) m) :
    FamilySupply L x m a b := by
  obtain ⟨r,p,t,y,n,hp,hn,hf⟩ := family_template L x m a b hm ha hc
  apply Supply.expand (s := r) (p := p)
  apply Supply.map (i := t) (located_progression y n hn) hn (Nat.mul_pos hm hp)
  intro k j z hz
  obtain ⟨he,hs⟩ := hf k
  constructor
  · rwa [steps_add, he]
  · intro i hi
    rwa [steps_add, hs i hi, he]

private theorem long_list {P : Nat → Prop} (h : ∀ r, ∃ k, r < k ∧ P k)
    (L r : Nat) : ∃ xs : List Nat, xs.Nodup ∧ xs.length=L ∧ ∀ i ∈ xs, r < i ∧ P i := by
  induction L generalizing r with
  | zero => exact ⟨[],by simp⟩
  | succ L ih =>
    obtain ⟨k,hk,hp⟩ := h r
    obtain ⟨ys,hn,hl,hy⟩ := ih k
    refine ⟨k::ys,List.nodup_cons.mpr ⟨fun he => Nat.lt_irrefl k (hy k he).1,hn⟩,
      by simp [hl],?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hk,hp⟩
    · exact ⟨Nat.lt_trans hk (hy _ hi).1,(hy _ hi).2⟩

/-- Restricting the window to a fixed multiple of z makes the time
bound absolute. As z varies the resulting indices are unbounded. -/
theorem Supply.unbounded {w m : Nat} {P : Nat → Nat → Nat → Prop} (h : Supply w m P) :
    ∃ B, ∀ r, ∃ k, r < k ∧ ∃ t, t ≤ B ∧ ∃ z, P k t z := by
  obtain ⟨K,C,hK,_,H⟩ := h 1 (by decide)
  refine ⟨C*(2*K),?_⟩
  intro r
  let z := 3*(w+m*r)+1
  have hz : 0<z := by unfold z; omega
  obtain ⟨k,t,⟨hl,hu⟩,ht,hp⟩ := H z (K*z) (by unfold z; omega) (Nat.le_refl _)
  have hl' : w+m*r < w+m*k := Nat.lt_of_lt_of_le
    (show w+m*r < z by unfold z; omega) (Nat.le_trans (Nat.le_mul_of_pos_left z hK) (Nat.le_of_lt hl))
  refine ⟨k,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hl'),t,?_,z,hp⟩
  have ht' : 2^t ≤ C*(2*K) := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ (by omega))
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) ht'

/-- The power-of-six condition classifies not only fixed-time
subprogressions, but also the interval-and-deadline property. -/
theorem family_supply_iff (L x m : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) :
    FamilySupply L x m a b ↔ ∀ i, i < L → Compatible (a i) m := by
  refine ⟨?_,located_family L x m a b hm ha⟩
  intro hs i hi
  apply Classical.byContradiction
  intro hbad
  obtain ⟨B,hB⟩ := Supply.unbounded hs
  obtain ⟨xs,hn,hl,hxs⟩ := long_list hB (2^B+1) 0
  have hcount := incompatible_count hbad (b i) x B xs hn (fun k hk => by
    obtain ⟨_,t,ht,z,h₁,h₂⟩ := hxs k hk
    exact ⟨t,ht,(h₂ i hi).trans h₁.symm⟩)
  omega

/-- All L+1 consecutive starts lie inside the specified interval,
the first is in the requested progression, and they reach the target
at a common time with bounded overhead. -/
theorem located_block (L m r d : Nat) (hm : 0 < m) (hd : 0 < d) :
    ∃ K C : Nat, 0 < K ∧ 0 < C ∧ ∀ z X : Nat, z%3 ≠ 0 → K*z ≤ X →
      ∃ k t : Nat, X < r+m*k ∧ d*(r+m*k+L) ≤ (d+1)*X ∧
        2^t*z ≤ C*(r+m*k) ∧ ∀ i, i ≤ L → steps t (r+m*k+i) = z := by
  have H := located_family L r m (fun _ => m) (fun i => r+(i+1)) hm
    (fun _ _ => hm) (fun _ _ => Compatible.refl _)
  obtain ⟨K,C,hK,hC,F⟩ := H (2*d) (by omega)
  refine ⟨K+2*d*L,C,by omega,hC,?_⟩
  intro z X hz hX
  have h₁ : K*z ≤ X := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hX
  have h₂ : 2*d*L ≤ X := Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<z)) hX)
  obtain ⟨k,t,⟨hl,hu⟩,ht,he,hf⟩ := F z X hz h₁
  refine ⟨k,t,hl,?_,ht,?_⟩
  · rw [Nat.mul_assoc 2, Nat.succ_mul (2*d)] at hu
    rw [Nat.mul_assoc 2] at h₂
    rw [Nat.mul_add d, Nat.succ_mul]
    rw [Nat.mul_assoc 2] at hu
    omega
  · intro i hi
    cases i with
    | zero => exact he
    | succ i =>
      rw [Nat.add_right_comm r]
      exact hf i (by omega)

/-- Every component contains arbitrarily long blocks in every sufficiently
large interval of a fixed relative width, with the anchor in any progression. -/
theorem component_window {x : Nat} (hx : 0 < x) (L m r d : Nat) (hm : 0 < m) (hd : 0 < d) :
    ∃ N, ∀ X, N ≤ X → ∃ k, X < r+m*k ∧ d*(r+m*k+L) ≤ (d+1)*X ∧
      ∀ i, i ≤ L → Linked x (r+m*k+i) := by
  obtain ⟨z,hz,h3⟩ := component_mod hx 3 1 (by decide)
  obtain ⟨K,_,_,_,H⟩ := located_block L m r d hm hd
  refine ⟨K*z,?_⟩
  intro X hX
  obtain ⟨k,t,hl,hu,_,he⟩ := H z X (by omega) hX
  refine ⟨k,hl,hu,?_⟩
  intro i hi
  have h := (steps_reach t (r+m*k+i)).linked (by omega)
  rw [he i hi] at h
  exact hz.trans h.symm

end Collatz
