import Collatz.PhasePeriodBounds
import Collatz.CutLabels

/-!
# Reciprocal bounds for twelve successive odd inputs
-/

namespace Collatz.Drop

open Finset Function
open scoped Classical

/-- All inputs used in this estimate are at least 2^24. -/
def floorValue : ℕ := 16777216

def scale : ℕ := 10000

def effective : ℕ := 22400000

private def shift (h : ℕ) : ℕ := (3^h : ℕ).log2

private def after (h : ℕ) : ℕ :=
  (scale * 2^shift h + (3^h-1)) / 3^h

private def before (h : ℕ) : ℕ :=
  let d := 2^(shift h+1)*floorValue^h
  (scale * (3*floorValue+1)^h + (d-1)) / d

/-- The least odd input in a block has index r, starting at zero. -/
private def price (r i : ℕ) :=
  if r ≤ i then after (i-r) else before (r-i)

private def charge (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => charge r k * (3*(floorValue*scale) + price r k)

private theorem small_values : ∀ i : Fin 12,
    let h := i.val
    (3*floorValue+1)^h < 2^(shift h+1)*floorValue^h ∧
    scale*2^shift h ≤ after h * 3^h ∧
    scale*(3*floorValue+1)^h ≤ before h * (2^(shift h+1)*floorValue^h) ∧
    (h = 0 ∨ 2^shift h < 3^h) := by
  decide +kernel

private theorem block_values : ∀ i : Fin 12,
    charge i.val 12 * effective^12 ≤
       (3*effective+1)^12 * (floorValue*scale)^12 := by
  decide +kernel

private theorem forward {n k : ℕ} (ha : ∀ i < k, floorValue ≤ shortcut^[i] n)
    (hn : floorValue ≤ n) (hle : n ≤ shortcut^[k] n) (hq : oddInputs k n < 12) :
    floorValue*scale ≤ after (oddInputs k n) * shortcut^[k] n := by
  let q := oddInputs k n
  obtain ⟨hp,hb,_,_⟩ := small_values ⟨q,hq⟩
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn
  have hh : 2^k*floorValue^q ≤ (3*floorValue+1)^q := by
    apply Nat.le_of_mul_le_mul_right _ hn'
    exact (Nat.mul_le_mul_left _ hle).trans (Phase.odd_upper _ _ _ ha)
  have ht : k ≤ shift q :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_mul_lt_mul_right (hh.trans_lt hp)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  calc
    _ ≤ scale*(2^shift q)*n := by
      rw [mul_comm floorValue, mul_assoc, mul_assoc, mul_comm floorValue]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) hn)
    _ ≤ after q*3^q*n := Nat.mul_le_mul_right _ hb
    _ ≤ after q*(2^k*shortcut^[k] n) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Digit.homogeneous_le k n)
    _ = _ := by unfold q; ring

private theorem backward {n k : ℕ} (ha : ∀ i < k, floorValue ≤ shortcut^[i] n)
    (hn : floorValue ≤ shortcut^[k] n) (hle : shortcut^[k] n ≤ n)
    (hp : 0 < oddInputs k n) (hq : oddInputs k n < 12) :
    floorValue*scale ≤ before (oddInputs k n) * n := by
  let q := oddInputs k n
  obtain ⟨_,_,hb,hl⟩ := small_values ⟨q,hq⟩
  have hn' : 0 < n := lt_of_lt_of_le (by decide) (hn.trans hle)
  have hh : 3^q ≤ 2^k :=
    Nat.le_of_mul_le_mul_right ((Digit.homogeneous_le k n).trans
      (Nat.mul_le_mul_left _ hle)) hn'
  have ht : shift q+1 ≤ k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((hl.resolve_left hp.ne').trans_le hh)
  have hm : 2^(shift q+1)*floorValue^q ≤ 2^k*floorValue^q :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(shift q+1)*floorValue^q by
    unfold floorValue; positivity)
  calc
    _ ≤ scale*(2^k*floorValue^q*shortcut^[k] n) := by
      rw [mul_comm floorValue,mul_assoc,mul_comm floorValue]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hn)
    _ ≤ scale*((3*floorValue+1)^q*n) :=
      Nat.mul_le_mul_left _ (Phase.odd_upper _ _ _ ha)
    _ ≤ before q*(2^(shift q+1)*floorValue^q)*n := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hb
    _ = _ := by unfold q; ring

private theorem add_count {i j : ℕ} (h : i ≤ j) (n : ℕ) :
    oddInputs j n = oddInputs i n + oddInputs (j-i) (shortcut^[i] n) := by
  rw [← oddInputs_add_steps, Nat.add_sub_of_le h]

private theorem strict_count {i j n : ℕ} (h : i < j) (ho : shortcut^[i] n%2 = 1) :
    oddInputs i n < oddInputs j n := by
  rw [add_count (show i+1 ≤ j from h), Cut.count_succ, ho]
  omega

private theorem block_prices {t n : ℕ} (hq : oddInputs t n = 12)
    (ha : ∀ i < t, floorValue ≤ shortcut^[i] n) :
    ∃ r < 12, ∀ i < t, shortcut^[i] n%2 = 1 →
        floorValue*scale ≤ price r (oddInputs i n) * shortcut^[i] n := by
  let S := (range t).filter (fun i => shortcut^[i] n%2 = 1)
  have hs : S.Nonempty := by
    by_contra h
    have he (i : ℕ) (hi : i ≤ t) : oddInputs i n = 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hu : i ∉ S := fun hm => h ⟨i,hm⟩
        simp only [S,mem_filter,mem_range] at hu
        rw [Cut.count_succ,ih (by omega)]
        omega
    have := he t le_rfl
    omega
  obtain ⟨a,hm,hl⟩ := exists_min_image S (fun i => shortcut^[i] n) hs
  obtain ⟨hat,hao⟩ := mem_filter.mp hm
  replace hat := mem_range.mp hat
  have har := strict_count hat hao
  refine ⟨oddInputs a n,by omega,?_⟩
  intro i hi ho
  have hmin : shortcut^[a] n ≤ shortcut^[i] n :=
    hl i (mem_filter.mpr ⟨mem_range.mpr hi,ho⟩)
  have hit := strict_count hi ho
  have hbound (x y : ℕ) (hy : y < t) (j : ℕ) (hj : j < y-x) :
      floorValue ≤ shortcut^[j] (shortcut^[x] n) := by
    rw [← iterate_add_apply]
    exact ha _ (by omega)
  have he {x y : ℕ} (h : x ≤ y) : shortcut^[y-x] (shortcut^[x] n) = shortcut^[y] n := by
    rw [← iterate_add_apply,Nat.sub_add_cancel h]
  rcases le_or_gt a i with hai|hia
  · have hc := add_count hai n
    rw [price,ite_eq_left (by omega),show oddInputs i n - oddInputs a n =
      oddInputs (i-a) (shortcut^[a] n) by omega]
    have hh := forward (hbound a i hi) (ha a hat) ((he hai).symm ▸ hmin) (by omega)
    rwa [he hai] at hh
  · have hc := add_count hia.le n
    have hx := strict_count hia ho
    rw [price,ite_eq_right (by omega),show oddInputs a n - oddInputs i n =
      oddInputs (a-i) (shortcut^[i] n) by omega]
    exact backward (hbound i a hat) (by rw [he hia.le]; exact ha a hat)
      (by rw [he hia.le]; exact hmin) (by omega) (by omega)

private theorem path_price (r t n : ℕ)
    (h : ∀ i < t, shortcut^[i] n%2 = 1 →
        floorValue*scale ≤ price r (oddInputs i n) * shortcut^[i] n) :
    2^t*(floorValue*scale)^oddInputs t n*shortcut^[t] n ≤ charge r (oddInputs t n)*n := by
  induction t with
  | zero => simp [oddInputs,charge]
  | succ t ih =>
    specialize ih (fun i hi => h i (by omega))
    rw [Cut.count_succ,iterate_succ_apply',pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] n) with he|ho
    · have hs : 2 * shortcut (shortcut^[t] n) = shortcut^[t] n := by
        simp [shortcut,he]; omega
      rw [he,add_zero]
      calc
        _ = 2^t*(floorValue*scale)^oddInputs t n*(2*shortcut (shortcut^[t] n)) := by ring
        _ ≤ _ := by rwa [hs]
    · let b := 3*(floorValue*scale) + price r (oddInputs t n)
      have hs : 2 * shortcut (shortcut^[t] n) = 3*shortcut^[t] n+1 := by
        simp [shortcut,ho]; omega
      have hc : floorValue*scale*(2 * shortcut (shortcut^[t] n)) ≤ b * shortcut^[t] n := by
        rw [hs]
        unfold b
        linarith only [h t (by omega) ho]
      rw [ho,charge,pow_succ]
      calc
        _ = 2^t*(floorValue*scale)^oddInputs t n*
            (floorValue*scale*(2*shortcut (shortcut^[t] n))) := by ring
        _ ≤ 2^t*(floorValue*scale)^oddInputs t n*(b*shortcut^[t] n) :=
          Nat.mul_le_mul_left _ hc
        _ = 2^t*(floorValue*scale)^oddInputs t n*shortcut^[t] n*b := by ring
        _ ≤ charge r (oddInputs t n)*n*b := Nat.mul_le_mul_right _ ih
        _ = _ := by unfold b; ring

theorem twelve {t n : ℕ} (hq : oddInputs t n = 12)
    (ha : ∀ i < t, floorValue ≤ shortcut^[i] n) :
    2^t * effective^12 * shortcut^[t] n ≤ (3*effective+1)^12 * n := by
  obtain ⟨r,hr,h⟩ := block_prices hq ha
  have hh := path_price r t n h
  rw [hq] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (floorValue*scale)^12 by
    unfold floorValue scale; positivity)
  calc
    _ = 2^t*(floorValue*scale)^12*shortcut^[t] n*effective^12 := by ring
    _ ≤ charge r 12*n*effective^12 := Nat.mul_le_mul_right _ hh
    _ = charge r 12*effective^12*n := by ring
    _ ≤ (3*effective+1)^12*(floorValue*scale)^12*n :=
      Nat.mul_le_mul_right _ (block_values ⟨r,hr⟩)
    _ = _ := by ring

end Collatz.Drop
