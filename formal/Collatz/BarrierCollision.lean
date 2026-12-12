import Collatz.BarrierResidue
import Collatz.BarrierSlide
import Mathlib.Data.Int.Interval

/-!
# Residue lists from collisions of rounded offsets

A collision with fixed top digits leaves a small difference between
a binary multiple and a ternary multiple. At a separated cut the
difference vanishes. At the first cut there are few possible
coefficients of the ternary multiple.
-/

namespace Collatz.Barrier

open Finset

private theorem zero_count_offset {u x : ℕ} (ht : oddInputs u x = 0) :
    offset u x = 0 := by
  suffices 2^u * shortcut^[u] x = x by simp [offset, this, ht]
  induction u generalizing x with
  | zero => simp
  | succ u ih =>
    rw [oddInputs] at ht
    have he : x = 2 * (x/2) := by omega
    have hd : 2 * shortcut x = x := by
      conv => lhs; rw [he, shortcut_even]
      exact he.symm
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih (by omega), hd]

private theorem offset_const {P u t x : ℕ} (hp : P ≤ 16) (hx : x ∈ slab P u t) :
    offset u x = if t = 0 then 0 else 1 := by
  obtain ⟨hx,hc,hb⟩ := mem_filter.mp hx
  have hlt := mem_range.mp hx
  rw [Nat.sub_eq_zero_of_le hp, pow_zero] at hb
  split
  · exact zero_count_offset (by omega)
  · by_contra he
    have hd : 2^u ∣ 3^t*x := by
      refine ⟨shortcut^[u] x, ?_⟩
      have h := offset_eq u x
      rw [hc, show offset u x = 0 by omega, add_zero] at h
      exact h
    have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt ((coprime u t).dvd_of_dvd_mul_left hd) hlt
    subst x
    have hc0 : ∀ i, oddInputs i 0 = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => simp [oddInputs,shortcut,ih]
    rw [hc0] at hc
    omega

private theorem offset_diff {P u t x y z w : ℕ}
    (hx : x ∈ slab P u t) (hy : y ∈ slab P u t)
    (hz : z ∈ slab P u t) (hw : w ∈ slab P u t) :
    ((offset u x:ℤ) - offset u y - offset u z + offset u w).natAbs ≤ 2^(P-12) := by
  by_cases hp : P ≤ 16
  · rw [offset_const hp hx, offset_const hp hy, offset_const hp hz, offset_const hp hw]
    simp
  have h2 : 2 * 2^(P-16) ≤ 2^(P-12) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a := (mem_filter.mp hx).2.2
  have b := (mem_filter.mp hy).2.2
  have c := (mem_filter.mp hz).2.2
  have e := (mem_filter.mp hw).2.2
  omega

private theorem source_decompose (r s u x : ℕ) :
    ∃ d : ℤ, (3:ℤ)^s * src r s (offset u x) + offset u x = 2^r*d := by
  obtain ⟨d,hd⟩ := src_dvd r s (offset u x)
  exact ⟨d, by exact_mod_cast hd⟩

private theorem endpoint_decompose {P u t x : ℕ} (hx : x ∈ slab P u t) :
    (3:ℤ)^t * x + offset u x = 2^u*(shortcut^[u] x:ℤ) := by
  have he := offset_eq u x
  rw [(mem_filter.mp hx).2.1] at he
  exact_mod_cast he

private theorem collision {P r s u t x y z w : ℕ}
    (hx : x ∈ slab P u t) (hy : y ∈ slab P u t)
    (hz : z ∈ slab P u t) (hw : w ∈ slab P u t)
    (h : high P r s u x + high P r s u w = high P r s u y + high P r s u z) :
    ∃ W V E : ℤ, V.natAbs ≤ 4 * 2^(r-P) ∧ E.natAbs ≤ 2^(P-12) ∧
      (2:ℤ)^r*W = 3^s*V + E ∧ (2:ℤ)^u ∣ 3^t*((x:ℤ)-y-z+w) + E := by
  let f := fun j => src r s (offset u j)
  obtain ⟨a,ha⟩ := source_decompose r s u x
  obtain ⟨b,hb⟩ := source_decompose r s u y
  obtain ⟨c,hc⟩ := source_decompose r s u z
  obtain ⟨d,hd⟩ := source_decompose r s u w
  refine ⟨a-b-c+d,(f x:ℤ)-f y-f z+f w,
    (offset u x:ℤ)-offset u y-offset u z+offset u w,?_,offset_diff hx hy hz hw,?_,?_⟩
  · have hr (i : ℕ) : f i % 2^(r-P) < 2^(r-P) := Nat.mod_lt _ (by positivity)
    have e (i : ℕ) : f i % 2^(r-P) + 2^(r-P) * high P r s u i = f i :=
      Nat.mod_add_div _ _
    have e' := congrArg (fun j : ℕ => 2^(r-P)*j) h
    rw [Nat.mul_add,Nat.mul_add] at e'
    have hx' := e x
    have hy' := e y
    have hz' := e z
    have hw' := e w
    have rx := hr x
    have ry := hr y
    have rz := hr z
    have rw' := hr w
    omega
  · dsimp only [f]
    linear_combination -ha + hb + hc - hd
  · refine ⟨(shortcut^[u] x:ℤ)-shortcut^[u] y-shortcut^[u] z+shortcut^[u] w, ?_⟩
    linear_combination endpoint_decompose hx - endpoint_decompose hy -
      endpoint_decompose hz + endpoint_decompose hw

private theorem cancel_ternary {u t : ℕ} {x : ℤ} (h : (2:ℤ)^u ∣ 3^t*x) :
    x % 2^u = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h
  exact (coprime u t).dvd_of_dvd_mul_left h

/-- A separated cut admits just the zero residue. -/
theorem middle_list {P r s u t : ℕ} (_hp : P ≤ r) (_hu : u ≤ r)
    (hs : NoSmall P r s) : ListOK {0} P r s u t := by
  intro x hx y hy z hz w hw h
  obtain ⟨W,V,E,hV,hE,he,hd⟩ := collision hx hy hz hw h
  have eq : (2:ℤ)^r*W = 3^s*V := hs W V hV (by rw [he, add_sub_cancel_left]; exact hE)
  have e0 : E = 0 := by omega
  rw [e0, add_zero] at hd
  exact ⟨0,mem_singleton_self _, by rw [sub_zero]; exact cancel_ternary hd⟩

private theorem coeff_bound {P r s : ℕ} (hP : P ≤ r) (hs : 3^s ≤ 2^P)
    {W V E : ℤ} (hV : V.natAbs ≤ 4 * 2^(r-P)) (hE : E.natAbs ≤ 2^(P-12))
    (he : (2:ℤ)^r*W = 3^s*V + E) : W.natAbs ≤ 5 := by
  have he' := congrArg Int.natAbs he
  have hc := he'.le.trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hc
  change 2^r * W.natAbs ≤ 3^s * V.natAbs + E.natAbs at hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  calc
    _ ≤ _ := hc
    _ ≤ 2^P * (4 * 2^(r-P)) + 2^r := Nat.add_le_add (Nat.mul_le_mul hs hV)
      (hE.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = 4 * (2^P * 2^(r-P)) + 2^r := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hP]; ring

private theorem residual_bound {m s : ℕ}
    (hlo : 2^(973*m) ≤ 3^s * 2^(3*m/5)) :
    2^(1000*m-12) ≤ 3^s * 2^(28*m) := by
  calc
    _ ≤ 2^(973*m + (28*m - 3*m/5)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(973*m) * 2^(28*m-3*m/5) := by rw [pow_add]
    _ ≤ 3^s * 2^(3*m/5) * 2^(28*m-3*m/5) := Nat.mul_le_mul_right _ hlo
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (show 3*m/5 ≤ 28*m by omega)]

private theorem location {r s B : ℕ} {W V E : ℤ}
    (hb : E.natAbs ≤ 3^s * B) (he : (2:ℤ)^r*W = 3^s*V + E) :
    V - (2:ℤ)^r*W / 3^s ∈ Icc (-(B:ℤ)) (B:ℤ) := by
  have hpos : (0:ℤ) < 3^s := by positivity
  have he' : (E.natAbs:ℤ) ≤ (3:ℤ)^s * B := by exact_mod_cast hb
  rw [mem_Icc]
  have hleft : (2:ℤ)^r*W / 3^s ≤ V + B := by
    apply (Int.ediv_le_iff_le_mul hpos).mpr
    rw [he,add_mul, mul_comm V, mul_comm (B:ℤ)]
    omega
  have hright : V - (B:ℤ) ≤ (2:ℤ)^r*W / 3^s := by
    apply (Int.le_ediv_iff_mul_le hpos).mpr
    rw [he,sub_mul, mul_comm V, mul_comm (B:ℤ)]
    omega
  omega

private noncomputable def shifts (r s m : ℕ) : Finset ℤ :=
  ((Icc (-5:ℤ) 5) ×ˢ (Icc (-((2:ℤ)^(28*m))) (2^(28*m)))).image
    (fun p => (2:ℤ)^r*p.1 / 3^s + p.2)

private theorem shifts_card (r s m : ℕ) (hm : 100 ≤ m) :
    (shifts r s m).card ≤ 2^(29*m) := by
  unfold shifts
  apply card_image_le.trans
  rw [card_product, Int.card_Icc, Int.card_Icc]
  have he : ((2:ℤ)^(28*m) + 1 - -2^(28*m)).toNat = 2*2^(28*m)+1 := by
    have hc : (2:ℤ)^(28*m) = ↑((2:ℕ)^(28*m)) := by push_cast; rfl
    omega
  rw [he, show (5 + 1 - (-5:ℤ)).toNat = 11 from rfl]
  have hl : 64 * 2^(28*m) ≤ 2^(29*m) := by
    rw [show (64:ℕ) = 2^6 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos (28*m)
  omega

/-- At the first block the small ternary coefficients lie near one
of eleven centers, yielding a short list independently of k. -/
theorem first_list {m k s : ℕ} (hm : 100 ≤ m) (hk : 20000*m ≤ k)
    (hlo : 2^(973*m) ≤ 3^s * 2^(3*m/5)) (hhi : 3^s ≤ 2^(1000*m)) :
    ∃ J : Finset ℤ, J.card ≤ 2^(29*m) ∧ ListOK J (1000*m) (k+1000*m) s (973*m) s := by
  refine ⟨shifts (k+1000*m) s m,shifts_card _ _ m hm,?_⟩
  intro x hx y hy z hz w hw h
  obtain ⟨W,V,E,hV,hE,he,hd⟩ := collision hx hy hz hw h
  have hW := coeff_bound (by omega) hhi hV hE he
  have hb := location (hE.trans (residual_bound hlo)) he
  refine ⟨V,?_,?_⟩
  · have hw' : W ∈ Icc (-5:ℤ) 5 := by rw [mem_Icc]; omega
    push_cast at hb
    exact mem_image.mpr ⟨(W,V - (2:ℤ)^(k+1000*m)*W / 3^s),
      mem_product.mpr ⟨hw',hb⟩,add_sub_cancel _ _⟩
  · have hv : (2:ℤ)^(973*m) ∣ 3^s*V + E := by
      rw [← he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) W
    apply cancel_ternary (t := s)
    convert dvd_sub hd hv using 1
    ring

end Collatz.Barrier
