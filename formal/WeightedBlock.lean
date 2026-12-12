import Std

/-! Weighted quadrature on one finite block. The underlying rotation, the
choice of block, and the estimate for its unweighted discrepancy are all
external to this elementary inequality. -/
namespace WeightedBlock

def mass {α : Type} (w : α → Nat) (xs : List α) : Nat := (xs.map w).sum

private theorem mass_bounds {α : Type} (w : α → Nat) (xs : List α) (m v : Nat)
    (range : ∀ a ∈ xs, m ≤ w a ∧ w a ≤ m+v) :
    xs.length*m ≤ mass w xs ∧ mass w xs ≤ xs.length*(m+v) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    obtain ⟨lo,up⟩ := range a (by simp)
    have ht := ih (fun b hb => range b (by simp [hb]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- For q entries, of which c are selected, take nominal mass proportion p/d.
Here e bounds |d c − p q|. If every weight lies in [m,m+v], the scaled
weighted error is at most d c v + e(m+v). The variation term involves c,
the number of selected entries, even when c is much smaller than q. -/
theorem weighted_block {α : Type} (w : α → Nat) (xs : List α) (sel : α → Bool)
    (m v p d e : Nat)
    (range : ∀ a ∈ xs, m ≤ w a ∧ w a ≤ m+v)
    (upper : d*(xs.filter sel).length ≤ p*xs.length+e)
    (lower : p*xs.length ≤ d*(xs.filter sel).length+e) :
    let c := (xs.filter sel).length
    let W := mass w xs
    let S := mass w (xs.filter sel)
    d*S ≤ p*W + d*c*v + e*(m+v) ∧
    p*W ≤ d*S + d*c*v + e*(m+v) := by
  dsimp only
  let c := (xs.filter sel).length
  let q := xs.length
  let W := mass w xs
  let S := mass w (xs.filter sel)
  change d*S ≤ p*W + d*c*v + e*(m+v) ∧ p*W ≤ d*S + d*c*v + e*(m+v)
  change d*c ≤ p*q+e at upper
  change p*q ≤ d*c+e at lower
  have boundW : q*m ≤ W ∧ W ≤ q*(m+v) := mass_bounds w xs m v range
  have boundS : c*m ≤ S ∧ S ≤ c*(m+v) :=
    mass_bounds w (xs.filter sel) m v (fun a ha => range a (List.mem_filter.mp ha).1)
  constructor
  · calc
      d*S ≤ d*(c*(m+v)) := Nat.mul_le_mul_left d boundS.2
      _ = d*c*m + d*c*v := by rw [← Nat.mul_assoc, Nat.mul_add]
      _ ≤ (p*q+e)*m + d*c*v :=
        Nat.add_le_add_right (Nat.mul_le_mul_right m upper) _
      _ = p*(q*m) + d*c*v + e*m := by rw [Nat.add_mul,Nat.mul_assoc]; omega
      _ ≤ p*W + d*c*v + e*(m+v) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left p boundW.1) _)
          (Nat.mul_le_mul_left e (Nat.le_add_right m v))
  · calc
      p*W ≤ p*(q*(m+v)) := Nat.mul_le_mul_left p boundW.2
      _ = (p*q)*(m+v) := (Nat.mul_assoc ..).symm
      _ ≤ (d*c+e)*(m+v) := Nat.mul_le_mul_right _ lower
      _ = d*(c*m) + d*c*v + e*(m+v) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc d c m]
      _ ≤ d*S + d*c*v + e*(m+v) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left d boundS.1) _) _

end WeightedBlock
