import Collatz.StrongResidue
import Collatz.BarrierSlide
import Mathlib.Data.Int.Interval

/-!
# Signed congruence lists for full blocks

The signed difference of the four truncated residues is at most twice
the modulus of the removed bits. This keeps its pairwise differences
in the range of the sliding separation theorem. At the separated cut
it suffices to group the numerator errors into short intervals.
-/

namespace Collatz.Barrier.Strong

open Finset

private theorem source_decompose (r s u x : ℕ) :
    ∃ d : ℤ, (3:ℤ)^s * src r s (offset u x) + offset u x = 2^r*d := by
  obtain ⟨d,hd⟩ := src_dvd r s (offset u x)
  exact ⟨d, by exact_mod_cast hd⟩

private theorem endpoint_decompose {P B t x : ℕ} (hx : x ∈ slab P t B) :
    (3:ℤ)^t * x + offset P x = 2^P*(shortcut^[P] x:ℤ) := by
  have he := offset_eq P x
  rw [(mem_filter.mp hx).2.1] at he
  exact_mod_cast he

private theorem collision {P r s B t x y z w : ℕ}
    (hx : x ∈ slab P t B) (hy : y ∈ slab P t B)
    (hz : z ∈ slab P t B) (hw : w ∈ slab P t B)
    (h : high P r s P x + high P r s P w = high P r s P y + high P r s P z) :
    ∃ W V E : ℤ, V.natAbs ≤ 2 * 2^(r-P) ∧ E.natAbs ≤ 2 * B ∧
      (2:ℤ)^r*W = 3^s*V + E ∧ (2:ℤ)^P ∣ 3^t*((x:ℤ)-y-z+w) + E := by
  let f := fun j => src r s (offset P j)
  obtain ⟨a,ha⟩ := source_decompose r s P x
  obtain ⟨b,hb⟩ := source_decompose r s P y
  obtain ⟨c,hc⟩ := source_decompose r s P z
  obtain ⟨d,hd⟩ := source_decompose r s P w
  refine ⟨a-b-c+d,(f x:ℤ)-f y-f z+f w,
    (offset P x:ℤ)-offset P y-offset P z+offset P w,?_,?_,?_,?_⟩
  · have hr (i : ℕ) : f i % 2^(r-P) < 2^(r-P) := Nat.mod_lt _ (by positivity)
    have e (i : ℕ) : f i % 2^(r-P) + 2^(r-P) * high P r s P i = f i :=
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
  · have a := (mem_filter.mp hx).2.2
    have b := (mem_filter.mp hy).2.2
    have c := (mem_filter.mp hz).2.2
    have d := (mem_filter.mp hw).2.2
    omega
  · dsimp only [f]
    linear_combination -ha + hb + hc - hd
  · refine ⟨(shortcut^[P] x:ℤ)-shortcut^[P] y-shortcut^[P] z+shortcut^[P] w, ?_⟩
    linear_combination endpoint_decompose hx - endpoint_decompose hy -
      endpoint_decompose hz + endpoint_decompose hw

private theorem cancel_ternary {u t : ℕ} {x : ℤ} (h : (2:ℤ)^u ∣ 3^t*x) :
    x % 2^u = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h
  exact (coprime u t).dvd_of_dvd_mul_left h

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

private theorem overhead (m : ℕ) (hm : 1000 ≤ m) : 20000000*m ≤ 2^(m/8) := by
  have ht : m/8-32 < 2^(m/8-32) := Nat.lt_two_pow_self
  have hp : (2:ℕ)^(m/8) = 4294967296 * 2^(m/8-32) := by
    rw [show (4294967296:ℕ) = 2^32 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  omega

private def signed (R : ℕ) := Icc (-(R:ℤ)) (R:ℤ)

private theorem signed_card (R : ℕ) : (signed R).card = 2*R+1 := by
  rw [signed, Int.card_Icc]
  omega

private theorem cell_bound {R B : ℕ} (hB : 0 < B)
    {E : ℤ} (he : E.natAbs ≤ R * B) : E / (B:ℤ) ∈ signed R := by
  have hb : (0:ℤ) < B := by exact_mod_cast hB
  have hu : (E.natAbs:ℤ) ≤ (R:ℤ) * B := by exact_mod_cast he
  rw [signed, mem_Icc]
  constructor
  · apply (Int.le_ediv_iff_mul_le hb).mpr
    rw [neg_mul]
    omega
  · apply (Int.ediv_le_iff_le_mul hb).mpr
    omega

private theorem cell_diff {B : ℕ} (hB : 0 < B)
    {E E' : ℤ} (he : E / (B:ℤ) = E' / (B:ℤ)) : (E-E').natAbs ≤ B := by
  have hb : (0:ℤ) < B := by exact_mod_cast hB
  have a := Int.emod_add_mul_ediv E (B:ℤ)
  have b := Int.emod_add_mul_ediv E' (B:ℤ)
  rw [he] at a
  have hu := Int.emod_nonneg E hb.ne'
  have hv := Int.emod_nonneg E' hb.ne'
  have hw := Int.emod_lt_of_pos E hb
  have hq := Int.emod_lt_of_pos E' hb
  omega

private theorem middle_cells {P r s t B R : ℕ} (hs : NoSmall P r s)
    (hb : 2*B ≤ R*2^(P-12)) :
    ∃ J : Finset ℤ, J.card ≤ 2*R+1 ∧ ListOK J P r s t B := by
  classical
  let Q (i A : ℤ) : Prop := ∃ W V E : ℤ,
    V.natAbs ≤ 2 * 2^(r-P) ∧ E / (2:ℤ)^(P-12) = i ∧
      (2:ℤ)^r*W = 3^s*V + E ∧ (2:ℤ)^P ∣ 3^t*A + E
  have hf (i : ℤ) : ∃ A, (∃ a, Q i a) → Q i A := by
    by_cases h : ∃ a, Q i a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf' using hf
  refine ⟨(signed R).image f, card_image_le.trans (signed_card _).le, ?_⟩
  intro x hx y hy z hz w hw h
  obtain ⟨W,V,E,hV,hE,he,hd⟩ := collision hx hy hz hw h
  let i := E / (2:ℤ)^(P-12)
  have hi : i ∈ signed R := by
    have hcell := cell_bound (Nat.two_pow_pos (P-12)) (hE.trans hb)
    push_cast at hcell
    exact hcell
  obtain ⟨W',V',E',hV',hE',he',hd'⟩ :=
    hf' i ⟨(x:ℤ)-y-z+w, W,V,E,hV,rfl,he,hd⟩
  refine ⟨f i, mem_image_of_mem f hi, ?_⟩
  have hnear : (E-E').natAbs ≤ 2^(P-12) := by
    apply cell_diff (Nat.two_pow_pos _)
    push_cast
    exact hE'.symm
  have hyd : (V-V').natAbs ≤ 4*2^(r-P) := by omega
  have hsum : (2:ℤ)^r*(W-W') - 3^s*(V-V') = E-E' := by
    linear_combination he - he'
  have heq := hs (W-W') (V-V') hyd (by rw [hsum]; exact hnear)
  have heq' : E = E' := by omega
  rw [heq'] at hd
  apply cancel_ternary (t := t)
  convert dvd_sub hd hd' using 1
  ring

/-- In a middle block only the quotient of the signed numerator error is needed. -/
theorem middle_list {m r s t d B : ℕ} (hm : 1000 ≤ m) (_hp : 1000*m ≤ r)
    (hs : NoSmall (1000*m) r s) (hb : B ≤ 1000*m*2^(1000*m+d)) :
    ∃ J : Finset ℤ, J.card ≤ 2^(d+m/8) ∧ ListOK J (1000*m) r s t B := by
  let R := 8192000*m*2^d
  have hv : 2*B ≤ R*2^(1000*m-12) := by
    calc
      _ ≤ 2 * (1000*m*2^(1000*m+d)) := Nat.mul_le_mul_left _ hb
      _ = R * 2^(1000*m-12) := by
        rw [show 1000*m+d = 12+(d+(1000*m-12)) by omega, pow_add, pow_add,
          show (2:ℕ)^12 = 4096 by decide]
        unfold R
        ring
  obtain ⟨J,hJ,hl⟩ := middle_cells (t := t) hs hv
  refine ⟨J, hJ.trans ?_, hl⟩
  have hv' := Nat.mul_le_mul_right (2^d) (overhead m hm)
  rw [pow_add, Nat.mul_comm (2^d)]
  have hlow := Nat.mul_le_mul_right (2^d) hm
  have hpos := Nat.two_pow_pos d
  unfold R
  rw [mul_assoc 8192000]
  rw [mul_assoc 20000000] at hv'
  omega


private theorem coeff_bound {P k s d B : ℕ} (hk : 2*P ≤ k)
    (hs : 3^s ≤ 2^(P+d)) (hb : B ≤ P*2^(P+d))
    {W V E : ℤ} (hV : V.natAbs ≤ 2 * 2^(k+P-P)) (hE : E.natAbs ≤ 2*B)
    (he : (2:ℤ)^(k+P)*W = 3^s*V + E) : W.natAbs ≤ 3 * 2^d := by
  have he' := congrArg Int.natAbs he
  have hc := he'.le.trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hc
  change 2^(k+P) * W.natAbs ≤ 3^s * V.natAbs + E.natAbs at hc
  have hb' : 2*B ≤ 2^k * 2^(P+d) := by
    apply (Nat.mul_le_mul_left 2 hb).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hk.trans Nat.lt_two_pow_self.le)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k+P))
  calc
    _ ≤ _ := hc
    _ ≤ 2^(P+d) * (2 * 2^(k+P-P)) + 2^k * 2^(P+d) :=
      Nat.add_le_add (Nat.mul_le_mul hs hV) (hE.trans hb')
    _ = _ := by rw [Nat.add_sub_cancel, pow_add, pow_add]; ring

private theorem first_card {m d G : ℕ} (hm : 1000 ≤ m) :
    (signed (3*2^d) ×ˢ signed (2000*m*2^G)).card ≤ 2^(d+G+m/8) := by
  rw [card_product, signed_card, signed_card]
  have hv : 2*(3*2^d) + 1 ≤ 7*2^d := by
    have := Nat.two_pow_pos d
    omega
  have hw : 2*(2000*m*2^G) + 1 ≤ 4001*m*2^G := by
    have ht : 0 < m*2^G := by positivity
    rw [mul_assoc 2000,mul_assoc 4001]
    omega
  calc
    _ ≤ 7*2^d * (4001*m*2^G) := Nat.mul_le_mul hv hw
    _ = 2^(d+G)*(28007*m) := by rw [pow_add]; ring
    _ ≤ 2^(d+G)*2^(m/8) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right m (by decide : 28007 ≤ 20000000)).trans
        (overhead m hm))
    _ = _ := (pow_add _ _ _).symm

/-- At the first block each possible binary coefficient confines the ternary
coefficient to a short interval, using the slope bound on the numerator. -/
theorem first_list {m k s d B G : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hs : 3^s ≤ 2^(1000*m+d)) (hb : B ≤ 1000*m*2^(1000*m+d))
    (hc : B ≤ 1000*m*3^s*2^G) :
    ∃ J : Finset ℤ, J.card ≤ 2^(d+G+m/8) ∧ ListOK J (1000*m) (k+1000*m) s s B := by
  let box := signed (3*2^d) ×ˢ signed (2000*m*2^G)
  let f := fun p : ℤ × ℤ => (2:ℤ)^(k+1000*m)*p.1 / 3^s + p.2
  refine ⟨box.image f, card_image_le.trans (first_card hm), ?_⟩
  intro x hx y hy z hz w hw h
  obtain ⟨W,V,E,hV,hE,he,hd⟩ := collision hx hy hz hw h
  have hW := coeff_bound (by omega) hs hb hV hE he
  have hE' : E.natAbs ≤ 3^s*(2000*m*2^G) := by
    apply (hE.trans (Nat.mul_le_mul_left 2 hc)).trans
    exact le_of_eq (by ring)
  have hv := location hE' he
  refine ⟨V,?_,?_⟩
  · have hw' : W ∈ signed (3*2^d) := by rw [signed,mem_Icc]; omega
    exact mem_image.mpr ⟨(W,V - (2:ℤ)^(k+1000*m)*W / 3^s),
      mem_product.mpr ⟨hw',hv⟩,add_sub_cancel _ _⟩
  · have hd' : (2:ℤ)^(1000*m) ∣ 3^s*V + E := by
      rw [← he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) W
    apply cancel_ternary (t := s)
    convert dvd_sub hd hd' using 1
    ring

end Collatz.Barrier.Strong
