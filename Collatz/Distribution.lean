import Collatz.Density
import Collatz.Windows

/-!
# From many endpoints to many starts

V X k describes the allowed starting indices at scale X.
P k t z records the simultaneous equations at ordinary time t.
A location estimate with controlled clock overhead converts a positive
lower density of targets into linearly many starts at *each* scale.
-/
namespace Collatz

def Route (V : Nat → Nat → Prop) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∃ K C : Nat, 0 < K ∧ 0 < C ∧ ∀ z X : Nat, z%3 ≠ 0 → K*z ≤ X →
    ∃ k t : Nat, V X k ∧ 2^t*z ≤ C*X ∧ P k t z

/-- A single deadline B works at all scales. Distinct indices can
have different endpoints z and arrival times t. -/
def ManyAtScale (V : Nat → Nat → Prop) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∃ B D : Nat, 0 < D ∧ ∀ X, D ≤ X →
    ∃ ks : List Nat, ks.Nodup ∧ X ≤ D * ks.length ∧
      ∀ k ∈ ks, V X k ∧ ∃ t z, t ≤ B ∧ P k t z

def Band (A : Nat → Prop) (W X k : Nat) : Prop := X < k ∧ k ≤ W*X ∧ A k

theorem Route.mono {V V' : Nat → Nat → Prop} {P P' : Nat → Nat → Nat → Prop}
    (h : Route V P) (hv : ∀ X k, V X k → V' X k) (hp : ∀ k t z, P k t z → P' k t z) :
    Route V' P' := by
  obtain ⟨K,C,hK,hC,H⟩ := h
  refine ⟨K,C,hK,hC,?_⟩
  intro z X hz hx
  obtain ⟨k,t,hl,ht,he⟩ := H z X hz hx
  exact ⟨k,t,hv _ _ hl,ht,hp _ _ _ he⟩

/-- The targets are chosen between n and R*n, with n = floor(X/(K*R)).
The time bound is then absolute, so a start can be counted only a
bounded number of times. -/
theorem Route.many {V : Nat → Nat → Prop} {P : Nat → Nat → Nat → Prop}
    (h : Route V P) (f : Nat → Nat → Nat)
    (single : ∀ k t z, P k t z → f t k = z) {S : Nat → Prop}
    (hs : Annular (fun z => z%3 ≠ 0 ∧ S z)) :
    ManyAtScale V (fun k t z => S z ∧ P k t z) := by
  obtain ⟨K,C,hK,hC,H⟩ := h
  obtain ⟨R,hR,hS⟩ := hs
  let M := K*R
  let B := C*(2*M)
  have hm : 0 < M := Nat.mul_pos hK hR
  refine ⟨B,2*M*(B+1),Nat.mul_pos (by omega) (by omega),?_⟩
  intro X hX
  let n := X/M
  have hn : 0 < n := (Nat.le_div_iff_mul_le hm).mpr (by
    have := Nat.le_mul_of_pos_right (2*M) (by omega : 0 < B+1)
    simp; omega)
  have hx : X ≤ 2*M*n := by
    calc
      _ ≤ M*(n+1) := Nat.le_of_lt (Nat.lt_mul_div_succ _ hm)
      _ ≤ M*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  obtain ⟨xs,hnd,hl,hxs⟩ := hS n hn
  let good := fun k => V X k ∧ ∃ t z, t ≤ B ∧ S z ∧ P k t z
  have cover (z : Nat) (hz : z ∈ xs) :
      ∃ k, good k ∧ ∃ t, t ≤ B ∧ f t k = z := by
    obtain ⟨hlo,hhi,hu,hsz⟩ := hxs z hz
    have hle : K*z ≤ X := by
      calc
        _ ≤ K*(R*n) := Nat.mul_le_mul_left _ hhi
        _ = M*n := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_div_le X M
    obtain ⟨k,t,hv,ht,hp⟩ := H z X hu hle
    have htb : t ≤ B := by
      apply Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      apply Nat.le_of_mul_le_mul_right _ (show 0<z by omega)
      unfold B
      rw [Nat.mul_assoc]
      exact Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.le_trans hx (Nat.mul_le_mul_left _ hlo)))
    exact ⟨k,⟨hv,t,z,htb,hsz,hp⟩,t,htb,single _ _ _ hp⟩
  obtain ⟨ks,hkn,hkl,hks⟩ := count_cover (P := good) (B := B) hnd f cover
  refine ⟨ks,hkn,?_,hks⟩
  calc
    _ ≤ 2*M*n := hx
    _ ≤ 2*M*(ks.length*(B+1)) := Nat.mul_le_mul_left _ (Nat.le_trans hl hkl)
    _ = _ := by ac_rfl

theorem ManyAtScale.lower {A : Nat → Prop} {W : Nat} {P : Nat → Nat → Nat → Prop}
    (h : ManyAtScale (Band A W) P) :
    ∃ B, LowerDensity (fun k => 0 < k ∧ A k ∧ ∃ t z, t ≤ B ∧ P k t z) := by
  obtain ⟨B,D,hD,H⟩ := h
  refine ⟨B,Annular.lower ⟨W*D+1,by omega,?_⟩⟩
  intro L hL
  obtain ⟨ks,hn,hl,hks⟩ := H (D*L) (Nat.le_mul_of_pos_right _ hL)
  refine ⟨ks,hn,Nat.le_of_mul_le_mul_left hl hD,?_⟩
  intro k hk
  obtain ⟨⟨hl,hu,ha⟩,hp⟩ := hks k hk
  have := Nat.le_mul_of_pos_left L hD
  rw [Nat.succ_mul, Nat.mul_assoc]
  exact ⟨by omega,by omega,by omega,ha,hp⟩

/-- A relative window for the entire block, with the start measured
in vertex coordinates. Each index denotes the block at r + m*k. -/
def BlockWindow (L m r d X k : Nat) : Prop :=
  X < r+m*k ∧ d*(r+m*k+L) ≤ (d+1)*X

def BlockHit (L m r k t z : Nat) : Prop :=
  ∀ i, i ≤ L → steps t (r+m*k+i) = z

theorem block_route (L m r d : Nat) (hm : 0 < m) (hd : 0 < d) :
    Route (BlockWindow L m r d) (BlockHit L m r) := by
  obtain ⟨K,C,hK,hC,H⟩ := located_block L m r d hm hd
  refine ⟨K,C*(d+1),hK,Nat.mul_pos hC (by omega),?_⟩
  intro z X hz hx
  obtain ⟨k,t,hl,hu,ht,he⟩ := H z X hz hx
  refine ⟨k,t,⟨hl,hu⟩,?_,he⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans ht (Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.le_add_right _ L) (Nat.le_trans (Nat.le_mul_of_pos_left _ hd) hu)))

theorem BlockHit.anchor {L m r k t z : Nat} (h : BlockHit L m r k t z) :
    steps t (r+m*k) = z := h 0 (Nat.zero_le _)

end Collatz
