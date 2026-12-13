import Collatz.Tail
import Collatz.Density

/-! A single doubling ray has zero upper density. -/
namespace Collatz

theorem ray_count {r u X : Nat} (hr : 0<r) (hx : X ≤ 2^u) :
    tally (Ray r) 0 X ≤ u := by
  obtain ⟨xs,hn,hl,hxs⟩ := tally_list (Ray r) 0 X
  have sub : xs ⊆ (List.range u).map (fun i => 2^i*r) := by
    intro y hy
    obtain ⟨_,hu,i,rfl⟩ := hxs y hy
    have hi : i<u := by
      apply Nat.lt_of_not_ge
      intro hge
      have := Nat.pow_le_pow_right (by decide : 0<2) hge
      have := Nat.le_mul_of_pos_right (2^i) hr
      omega
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [← hl]
  simpa using hn.length_le_of_subset sub

private theorem exp_beats_linear (c : Nat) :
    ∃ N, ∀ n, N≤n → c*(n+1)<2^n := by
  let N := 2*c+2*c
  have base : c*(N+1)<2^N := by
    have h : 2*c+1 ≤ 2^(2*c) := Nat.lt_two_pow_self
    have bound := Nat.mul_le_mul h h
    apply Nat.lt_of_lt_of_le _ (show (2*c+1)*(2*c+1) ≤ 2^N by unfold N; rw [Nat.pow_add]; exact bound)
    unfold N
    rw [show (2*c+1)*(2*c+1)=c*(2*c+2*c+1)+(3*c+1) by grind]
    omega
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact base
  | succ k ih =>
    have := Nat.le_mul_of_pos_right c (by omega : 0<N+k+1)
    rw [show N+k.succ+1=N+k+1+1 by omega,Nat.mul_succ c (N+k+1),Nat.add_succ N k,Nat.pow_succ']
    omega

theorem ray_zero_upper {r : Nat} (hr : 0<r) : ¬ UpperDensity (Ray r) := by
  rintro ⟨c,_,H⟩
  obtain ⟨N,hN⟩ := exp_beats_linear c
  obtain ⟨X,hX,h⟩ := H (2^N)
  have hp : 0<X := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hX
  obtain ⟨n,_,hn,hn'⟩ := crossing (P := fun j => X<2^j)
    (by simp; omega) (Nat.lt_two_pow_self (n := X))
  have hle : N ≤ n := Nat.le_of_not_gt fun hlt =>
    Nat.not_lt_of_ge hX (Nat.lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by decide) hlt))
  have hcount := ray_count hr (Nat.le_of_lt hn')
  exact hn (Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.mul_le_mul_left _ hcount)) (hN n hle))

theorem rich_of_upper {N x : Nat} (hx : N<x) (h : UpperDensity (Tail N x)) : Rich N x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr,_,_,H⟩ := thin_ray hx hn
  exact ray_zero_upper (by omega : 0<r) (h.mono (fun y => (H y).mp))

end Collatz
