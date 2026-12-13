import Collatz.Multiplicity

/-!
# Synchronous affine families

The form x + m*k is the reference. The other forms are b i + a i*k
with i < L. All restrictions on k are simultaneous.
-/

namespace Collatz

def Synchronized (L x m : Nat) (a b : Nat → Nat) (k t : Nat) : Prop :=
  ∀ i, i < L → steps t (b i + a i*k) = steps t (x+m*k)

/-- Preserve the mergers found so far by restricting the common parameter
to a finer progression and extending the common deadline. -/
theorem family_iff (L x m : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) :
    (∃ r p t : Nat, 0 < p ∧ ∀ k, Synchronized L x m a b (r+p*k) t) ↔
      ∀ i, i < L → Compatible (a i) m := by
  constructor
  · rintro ⟨r,p,t,hp,H⟩ i hi
    exact (synchronous_iff_compatible (b i) x (a i) m (ha i hi) hm).mp
      ⟨r,p,t,t,hp,rfl,fun k => H k i hi⟩
  · intro hc
    induction L with
    | zero => exact ⟨0,1,0,by decide,by intro k i hi; omega⟩
    | succ L ih =>
      obtain ⟨r,p,t,hp,H⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => hc i (by omega))
      have h := ((hc L (by omega)).mul p).fuse (Nat.mul_pos (ha L (by omega)) hp)
        (Nat.mul_pos hm hp) (b L + a L*r) (x+m*r)
      obtain ⟨s,q,u,v,hq,he,hu⟩ := h
      have huv : u=v := by omega
      subst v
      refine ⟨r+p*s,p*q,t+u,Nat.mul_pos hp hq,?_⟩
      intro k i hi
      rw [show r+p*s+p*q*k=r+p*(s+q*k) by grind]
      by_cases hlast : i = L
      · subst i
        apply steps_persist (i := u) _ (by omega)
        rw [Nat.mul_add, Nat.mul_add m, ← Nat.add_assoc, ← Nat.add_assoc,
            ← Nat.mul_assoc, ← Nat.mul_assoc m]
        exact hu k
      · exact steps_persist (H _ i (by omega)) (by omega)

/-- The common endpoint also ranges over an arithmetic progression. -/
theorem family_template (L x m : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) (hc : ∀ i, i < L → Compatible (a i) m) :
    ∃ r p t y n : Nat, 0 < p ∧ 0 < n ∧ ∀ k,
      steps t (x + m*(r+p*k)) = y+n*k ∧ Synchronized L x m a b (r+p*k) t := by
  obtain ⟨r,p,t,hp,H⟩ := (family_iff L x m a b hm ha).mpr hc
  obtain ⟨c,hc',_,hf⟩ := steps_affine t (x+m*r)
  refine ⟨r,p*2^t,t,steps t (x+m*r),c*(m*p),Nat.mul_pos hp (Nat.two_pow_pos _),
    Nat.mul_pos hc' (Nat.mul_pos hm hp),?_⟩
  intro k
  constructor
  · rw [show x+m*(r+p*2^t*k)=x+m*r+2^t*(m*p*k) by grind, hf, Nat.mul_assoc c]
  · rw [Nat.mul_assoc p]
    exact H _

/-- One finite ordinary-step bound works for all unit targets, all
the forms and the reference simultaneously. -/
theorem uniform_family (L x m K : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) (hc : ∀ i, i < L → Compatible (a i) m) :
    ∃ B, ∀ z : Nat, z%3 ≠ 0 → ∃ k t, K < k ∧ t ≤ B ∧
      steps t (x+m*k) = z ∧ ∀ i, i < L → steps t (b i + a i*k) = z := by
  obtain ⟨r,p,t,y,n,hp,hn,F⟩ := family_template L x m a b hm ha hc
  obtain ⟨B,hB⟩ := uniform_progression n y K hn
  refine ⟨t+B,?_⟩
  intro z hz
  obtain ⟨k,hk,j,hj,hz'⟩ := hB z hz
  obtain ⟨he,hs⟩ := F k
  have hle := Nat.le_mul_of_pos_left k hp
  refine ⟨r+p*k,t+j,by omega,by omega,?_,?_⟩
  · rw [steps_add, he, hz']
  · intro i hi
    rw [steps_add, hs i hi, he, hz']

/-- Each prescribed block length and starting progression has a uniform
bound. All members of the block reach the target at the very same time. -/
theorem uniform_block (L m r K : Nat) (hm : 0 < m) :
    ∃ B, ∀ z : Nat, z%3 ≠ 0 → ∃ k t, K < k ∧ t ≤ B ∧
      ∀ i, i ≤ L → steps t (r+m*k+i) = z := by
  obtain ⟨B,hB⟩ := uniform_family L r m K (fun _ => m) (fun i => r+(i+1)) hm
    (fun _ _ => hm) (fun _ _ => Compatible.refl _)
  refine ⟨B,?_⟩
  intro z hz
  obtain ⟨k,t,hk,ht,he,h⟩ := hB z hz
  refine ⟨k,t,hk,ht,?_⟩
  intro i hi
  cases i with
  | zero => exact he
  | succ i =>
    rw [Nat.add_right_comm r]
    exact h i (by omega)

/-- Arbitrarily late blocks in one prescribed component, on any progression. -/
theorem component_block {x : Nat} (hx : 0 < x) (L m r K : Nat) (hm : 0 < m) :
    ∃ k, K < k ∧ ∀ i, i ≤ L → Linked x (r+m*k+i) := by
  obtain ⟨z,hz,h3⟩ := component_mod hx 3 1 (by decide)
  obtain ⟨_,hB⟩ := uniform_block L m r K hm
  obtain ⟨k,t,hk,_,he⟩ := hB z (by omega)
  refine ⟨k,hk,?_⟩
  intro i hi
  have hpos := Nat.mul_pos hm (show 0 < k by omega)
  have h := (steps_reach t (r+m*k+i)).linked (by omega)
  rw [he i hi] at h
  exact hz.trans h.symm

end Collatz
