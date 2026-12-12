import Collatz.TritLaw
import Mathlib.Data.Int.ModEq

/-!
# Four-copy bounds at an arbitrary shift

At fixed odd count the offset difference is the terminal difference
multiplied by a unit modulo the trit modulus. A translated self-correlation
is at most the one at zero.
-/

namespace Collatz.Trit

open Finset Function Barrier

private noncomputable def countMatch {α β : Type} [DecidableEq β] (S : Finset α)
    (f g : α → β) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ S, if f u = g v then (1:ℝ) else 0

private theorem by_value {α β : Type} [DecidableEq β] (S : Finset α)
    (f g : α → β) (V : Finset β) (h : ∀ u ∈ S, f u ∈ V) :
    countMatch S f g = ∑ i ∈ V, ((S.filter fun u => f u = i).card:ℝ) *
      ((S.filter fun u => g u = i).card:ℝ) := by
  have hcard (p : α → Prop) [DecidablePred p] :
      ((S.filter p).card:ℝ) = ∑ u ∈ S, if p u then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp only [countMatch, hcard, sum_mul]
  rw [sum_comm (s := V)]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_eq_single_of_mem (f u) (h u hu)]
  · rw [ite_eq_left rfl, one_mul]
    exact sum_congr rfl (fun v _ => if_congr eq_comm rfl rfl)
  · intro i _ hi
    simp [Ne.symm hi]

private theorem shift_le {α β : Type} [DecidableEq β] (S : Finset α)
    (f g : α → β) (h : ∀ u v, f u = f v ↔ g u = g v) :
    countMatch S f g ≤ countMatch S f f := by
  classical
  let V := S.image f ∪ S.image g
  have hf : ∀ u ∈ S, f u ∈ V := fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hg : ∀ u ∈ S, g u ∈ V := fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  have he : countMatch S f f = countMatch S g g := by
    simp only [countMatch, h]
  suffices 2 * countMatch S f g ≤ countMatch S f f + countMatch S g g by linarith
  rw [by_value S f g V hf, by_value S f f V hf, by_value S g g V hg, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (((S.filter fun u => f u = i).card:ℝ) -
    ((S.filter fun u => g u = i).card:ℝ))]

private def diff (L m : ℕ) (j : ℤ) (u : ℕ × ℕ) : ℤ :=
  ((offset L u.1 : ℤ) - offset L u.2 + j) % 3^m

private theorem diff_shift (L m : ℕ) (j : ℤ) (u v : ℕ × ℕ) :
    diff L m 0 u = diff L m 0 v ↔ diff L m j u = diff L m j v := by
  simp only [diff, add_zero]
  exact ⟨fun h => Int.ModEq.add_right j h, Int.ModEq.add_right_cancel' j⟩

private theorem diff_eq (L m x y z w : ℕ) (j : ℤ) :
    ((offset L x : ℤ) - offset L y - offset L z + offset L w - j) % (3:ℤ)^m = 0 ↔
    diff L m 0 (x,y) = diff L m j (z,w) := by
  simp only [diff, add_zero]
  rw [show (offset L x : ℤ) - offset L y - offset L z + offset L w - j =
      ((offset L x : ℤ) - offset L y) - ((offset L z:ℤ) - offset L w + j) by omega]
  exact (Int.dvd_iff_emod_eq_zero.symm.trans Int.modEq_iff_dvd.symm).trans Int.modEq_comm

private def key (L m : ℕ) (u : ℕ × ℕ) : ℕ :=
  (((shortcut^[L] u.1:ℤ) - shortcut^[L] u.2) % (3:ℤ)^m).toNat

private theorem key_lt (L m : ℕ) (u : ℕ × ℕ) : key L m u < 3^m := by
  unfold key
  have h := Int.emod_lt_of_pos ((shortcut^[L] u.1:ℤ) - shortcut^[L] u.2)
    (show 0 < (3:ℤ)^m by positivity)
  have he : ((3^m:ℕ):ℤ) = (3:ℤ)^m := by push_cast; rfl
  omega

private theorem key_spec {L m x : ℕ} (hx : x < 3^m) (u : ℕ × ℕ) :
    key L m u = x ↔ shortcut^[L] u.1 ≡ 1 * shortcut^[L] u.2 + x [MOD 3^m] := by
  rw [one_mul, ← Int.natCast_modEq_iff]
  have hm : 0 < (3:ℤ)^m := by positivity
  have hx' : (x:ℤ) < 3^m := by exact_mod_cast hx
  have h := Int.emod_nonneg ((shortcut^[L] u.1:ℤ) - shortcut^[L] u.2) hm.ne'
  push_cast
  unfold key
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg h]
  conv_lhs => rhs; rw [← Int.emod_eq_of_lt (Int.natCast_nonneg x) hx']
  change _ ≡ _ [ZMOD (3:ℤ)^m] ↔ _
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  rw [show (x:ℤ) - ((shortcut^[L] u.1:ℤ) - shortcut^[L] u.2) =
      (shortcut^[L] u.2:ℤ) + x - shortcut^[L] u.1 by omega]

private theorem diff_key {L m : ℕ} {u v : ℕ × ℕ}
    (hu : u ∈ ending L m ×ˢ ending L m) (hv : v ∈ ending L m ×ˢ ending L m)
    (he : diff L m 0 u = diff L m 0 v) : key L m u = key L m v := by
  have ho {x : ℕ} (hx : x ∈ ending L m) : 2^L * shortcut^[L] x ≡ offset L x [MOD 3^m] := by
    rw [← offset_eq L x, (mem_filter.mp hx).2]
    exact Nat.ModEq.modulus_mul_add
  have ha : offset L u.1 + offset L v.2 ≡ offset L v.1 + offset L u.2 [MOD 3^m] := by
    rw [Nat.modEq_iff_dvd]
    simp only [diff, add_zero] at he
    have h' := Int.modEq_iff_dvd.mp (show
      (offset L u.1:ℤ) - offset L u.2 ≡ (offset L v.1:ℤ) - offset L v.2 [ZMOD (3:ℤ)^m]
      from he)
    push_cast
    rwa [show (offset L v.1:ℤ) + offset L u.2 - (offset L u.1 + (offset L v.2:ℤ)) =
      ((offset L v.1:ℤ) - offset L v.2) - (offset L u.1 - (offset L u.2:ℤ)) by omega]
  have h := ((ho (mem_product.mp hu).1).add (ho (mem_product.mp hv).2)).trans
    (ha.trans ((ho (mem_product.mp hv).1).add (ho (mem_product.mp hu).2)).symm)
  rw [← Nat.mul_add, ← Nat.mul_add] at h
  have hd := Nat.modEq_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime (coprime L m).symm h)
  push_cast at hd
  unfold key
  apply congrArg Int.toNat
  apply Int.modEq_iff_dvd.mpr
  rwa [show ((shortcut^[L] v.1:ℤ) - shortcut^[L] v.2) -
       ((shortcut^[L] u.1:ℤ) - shortcut^[L] u.2) =
    (shortcut^[L] v.1:ℤ) + shortcut^[L] u.2 -
      ((shortcut^[L] u.1:ℤ) + shortcut^[L] v.2) by omega]

private theorem pair_le (L m : ℕ) (j : ℤ) :
    countMatch (ending L m ×ˢ ending L m) (diff L m 0) (diff L m j) ≤
      ∑ x ∈ range (3^m), ((mainPairs m L L 1 x).card:ℝ)^2 := by
  let S := ending L m ×ˢ ending L m
  apply (shift_le S _ _ (diff_shift L m j)).trans
  have h : countMatch S (diff L m 0) (diff L m 0) ≤ countMatch S (key L m) (key L m) := by
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    split
    next h => rw [ite_eq_left (diff_key hu hv h)]
    next => split <;> simp
  apply h.trans
  rw [by_value S _ _ (range (3^m)) (fun u _ => mem_range.mpr (key_lt L m u))]
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  have hset : S.filter (fun u => key L m u = x) = mainPairs m L L 1 x := by
    exact filter_congr fun u _ => key_spec (mem_range.mp hx) u
  rw [hset, sq]

private theorem scale (L m x : ℕ) :
    mainMass m L L 1 x ^ 2 * (1+odds)^(4*L) =
      ((mainPairs m L L 1 x).card:ℝ)^2 * (odds^m)^4 := by
  unfold mainMass wt
  rw [Nat.mul_comm 4 L, pow_mul]
  have h : (1+odds)^L ≠ 0 := by have := odds_pos; positivity
  field_simp

theorem four_le (L m : ℕ) (j : ℤ) :
    (∑ x ∈ ending L m, ∑ y ∈ ending L m, ∑ z ∈ ending L m, ∑ w ∈ ending L m,
      if ((offset L x:ℤ) - offset L y - offset L z + offset L w - j) % (3:ℤ)^m = 0 then
        odds^oddInputs L x * odds^oddInputs L y * odds^oddInputs L z * odds^oddInputs L w
      else 0) ≤
    (∑ x ∈ range (3^m), (mainMass m L L 1 x)^2) * (1+odds)^(4*L) := by
  rw [sum_mul]
  simp only [scale, ← sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_le L m j) (by have := odds_pos; positivity))
  apply le_of_eq
  simp only [countMatch, sum_product, sum_mul]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
  simp only [(mem_filter.mp hx).2, (mem_filter.mp hy).2, (mem_filter.mp hz).2,
    (mem_filter.mp hw).2, diff_eq L m x y z w j]
  split <;> ring

end Collatz.Trit
