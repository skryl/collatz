import Collatz.StrongResidue
import Collatz.BarrierSlide
import Mathlib.Data.Int.Interval

/-!
# Exact and ternary lists for balanced collisions

For the first block, listing the possible integer coefficients of
the large power of two suffices modulo the ternary modulus. At the
separated middle block the signed numerator itself is determined by
its quotient upon division into short cells.
-/

namespace Collatz.Barrier.Strong

open Finset

private theorem source_decompose (r s u x : ℕ) :
    ∃ d : ℤ, (3:ℤ)^s * src r s (offset u x) + offset u x = 2^r*d := by
  obtain ⟨d,hd⟩ := src_dvd r s (offset u x)
  exact ⟨d, by exact_mod_cast hd⟩

private theorem collision {P L r s B t x y z w : ℕ}
    (hx : x ∈ slab L t B) (hy : y ∈ slab L t B)
    (hz : z ∈ slab L t B) (hw : w ∈ slab L t B)
    (h : high P r s L x + high P r s L w = high P r s L y + high P r s L z) :
    ∃ W V : ℤ, V.natAbs ≤ 2 * 2^(r-P) ∧
      ((offset L x:ℤ)-offset L y-offset L z+offset L w).natAbs ≤ 2 * B ∧
      (2:ℤ)^r*W = 3^s*V + ((offset L x:ℤ)-offset L y-offset L z+offset L w) := by
  let f := fun j => src r s (offset L j)
  obtain ⟨a,ha⟩ := source_decompose r s L x
  obtain ⟨b,hb⟩ := source_decompose r s L y
  obtain ⟨c,hc⟩ := source_decompose r s L z
  obtain ⟨d,hd⟩ := source_decompose r s L w
  refine ⟨a-b-c+d,(f x:ℤ)-f y-f z+f w,?_,?_,?_⟩
  · have hr (i : ℕ) : f i % 2^(r-P) < 2^(r-P) := Nat.mod_lt _ (by positivity)
    have e (i : ℕ) : f i % 2^(r-P) + 2^(r-P) * high P r s L i = f i :=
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

private def signed (R : ℕ) := Icc (-(R:ℤ)) (R:ℤ)

private theorem signed_card (R : ℕ) : (signed R).card = 2*R+1 := by
  rw [signed, Int.card_Icc]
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

private theorem first_coeff {k P f G B : ℕ} (hk : P ≤ k)
    (hb : B ≤ P*3^f*2^G) {W V E : ℤ} (hV : V.natAbs ≤ 2*2^(k+P-P))
    (hE : E.natAbs ≤ 2*B) (he : (2:ℤ)^(k+P)*W = 3^f*V + E) :
    W.natAbs * 2^P ≤ 4*3^f*2^G := by
  have hc := (congrArg Int.natAbs he).le.trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hc
  change 2^(k+P)*W.natAbs ≤ 3^f*V.natAbs + E.natAbs at hc
  rw [Nat.add_sub_cancel] at hV
  have h₁ : V.natAbs ≤ 2*2^k * 2^G :=
    hV.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos G))
  have h₂ : E.natAbs ≤ 2 * (2^k * 3^f * 2^G) :=
    hE.trans (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (hk.trans Nat.lt_two_pow_self.le)))))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  calc
    _ = 2^(k+P)*W.natAbs := by rw [pow_add]; ring
    _ ≤ _ := hc
    _ ≤ 3^f * (2*2^k * 2^G) + 2 * (2^k * 3^f * 2^G) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) h₂
    _ = _ := by ring

/-- In the initial block each coefficient fixes the signed numerator
difference modulo the ternary modulus. -/
theorem first_trit_list {P L k f G B : ℕ} (hp : 0 < P) (hk : P ≤ k)
    (hs : 2^P ≤ 3^f * 2^G) (hb : B ≤ P*3^f*2^G) :
    ∃ J : Finset ℤ, J.card * 2^P ≤ 20000*P*3^f*2^G ∧
      ∀ x ∈ slab L f B, ∀ y ∈ slab L f B, ∀ z ∈ slab L f B, ∀ w ∈ slab L f B,
        high P (k+P) f L x + high P (k+P) f L w =
          high P (k+P) f L y + high P (k+P) f L z →
        ∃ j ∈ J, ((offset L x:ℤ)-offset L y-offset L z+offset L w-j) % 3^f = 0 := by
  let R := 4*3^f*2^G / 2^P
  let h (W : ℤ) := (2:ℤ)^(k+P)*W
  refine ⟨(signed R).image h, ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ card_image_le).trans
    rw [signed_card, add_mul, one_mul, mul_assoc]
    have h₁ : R * 2^P ≤ 4*3^f*2^G := Nat.div_mul_le_self _ _
    calc
      _ ≤ 2*(4*3^f*2^G)+3^f*2^G := Nat.add_le_add (Nat.mul_le_mul_left _ h₁) hs
      _ = 9*3^f*2^G := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · intro x hx y hy z hz w hw hxy
    obtain ⟨W,V,hV,hE,he⟩ := collision hx hy hz hw hxy
    have hW := first_coeff hk hb hV hE he
    have hc : W.natAbs ≤ R := (Nat.le_div_iff_mul_le (Nat.two_pow_pos P)).mpr hW
    have hw' : W ∈ signed R := by rw [signed, mem_Icc]; omega
    refine ⟨h W, mem_image_of_mem h hw', Int.emod_eq_zero_of_dvd ⟨-V,?_⟩⟩
    unfold h
    linear_combination -he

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

private theorem middle_cells {P L r s t B R : ℕ} (hs : NoSmall P r s)
    (hb : 2*B ≤ R*2^(P-12)) :
    ∃ J : Finset ℤ, J.card ≤ 2*R+1 ∧
      ∀ x ∈ slab L t B, ∀ y ∈ slab L t B, ∀ z ∈ slab L t B, ∀ w ∈ slab L t B,
        high P r s L x + high P r s L w = high P r s L y + high P r s L z →
        (offset L x:ℤ)-offset L y-offset L z+offset L w ∈ J := by
  classical
  let Q (i E : ℤ) : Prop := ∃ W V : ℤ,
    V.natAbs ≤ 2 * 2^(r-P) ∧ E / (2:ℤ)^(P-12) = i ∧ (2:ℤ)^r*W = 3^s*V + E
  have hf (i : ℤ) : ∃ E, (∃ a, Q i a) → Q i E := by
    by_cases h : ∃ a, Q i a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf' using hf
  refine ⟨(signed R).image f, card_image_le.trans (signed_card _).le, ?_⟩
  intro x hx y hy z hz w hw h
  obtain ⟨W,V,hV,hE,he⟩ := collision hx hy hz hw h
  let E : ℤ := (offset L x:ℤ)-offset L y-offset L z+offset L w
  let i := E / (2:ℤ)^(P-12)
  have hi : i ∈ signed R := by
    have hcell := cell_bound (Nat.two_pow_pos (P-12)) (hE.trans hb)
    push_cast at hcell
    exact hcell
  obtain ⟨W',V',hV',hE',he'⟩ := hf' i ⟨E,W,V,hV,rfl,he⟩
  have hnear : (E-f i).natAbs ≤ 2^(P-12) := by
    apply cell_diff (Nat.two_pow_pos _)
    push_cast
    exact hE'.symm
  have hyd : (V-V').natAbs ≤ 4*2^(r-P) := by omega
  have hsum : (2:ℤ)^r*(W-W') - 3^s*(V-V') = E-f i := by
    change (2:ℤ)^r * W = 3^s * V + E at he
    linear_combination he - he'
  have heq := hs (W-W') (V-V') hyd (by rw [hsum]; exact hnear)
  have heq' : f i = E := by omega
  exact mem_image.mpr ⟨i,hi,heq'⟩

/-- A separated moving block needs at most one signed numerator per short
cell. The list cost is bounded relative to its split height. -/
theorem middle_offset_list {P L r s t u v B : ℕ} (hp : 12 ≤ P) (hs : NoSmall P r s)
    (hl : 2^P ≤ 2^u*3^v) (hb : B ≤ P*2^u*3^v) :
    ∃ J : Finset ℤ, J.card * 2^P ≤ 20000*P*2^u*3^v ∧
      ∀ x ∈ slab L t B, ∀ y ∈ slab L t B, ∀ z ∈ slab L t B, ∀ w ∈ slab L t B,
        high P r s L x + high P r s L w = high P r s L y + high P r s L z →
        (offset L x:ℤ)-offset L y-offset L z+offset L w ∈ J := by
  let D := 2^(P-12)
  let R := 2*B / D + 1
  have hd : 0 < D := Nat.two_pow_pos _
  have hc : 2*B ≤ R*D := by
    unfold R
    rw [add_mul, one_mul, mul_comm (2*B/D) D]
    have hm := Nat.mod_add_div (2*B) D
    have hr := Nat.mod_lt (2*B) hd
    omega
  obtain ⟨J,hJ,h⟩ := middle_cells (t := t) (L := L) hs hc
  refine ⟨J, (Nat.mul_le_mul_right _ hJ).trans ?_, h⟩
  have hr : R*D ≤ 2*B+D := by
    unfold R
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have he : 2^P = 4096 * D := by
    rw [show 4096 = (2:ℕ)^12 by decide]
    unfold D
    rw [← pow_add, Nat.add_sub_of_le hp]
  have ht : 2^P ≤ P*2^u*3^v := by
    rw [mul_assoc]
    exact hl.trans (Nat.le_mul_of_pos_left _ (by omega))
  calc
    _ = 8192*(R*D) + 2^P := by rw [he]; ring
    _ ≤ 8192*(2*B+D) + 2^P := Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _
    _ = 16384*B + 3*2^P := by rw [he]; ring
    _ ≤ 16384*(P*2^u*3^v) + 3*(P*2^u*3^v) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ht)
    _ = 16387*(P*2^u*3^v) := by ring
    _ ≤ 20000*(P*2^u*3^v) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

end Collatz.Barrier.Strong
