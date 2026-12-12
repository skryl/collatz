import Collatz.CutPacking
import Collatz.BiasPower

/-!
# Ternary cuts and excess labels of high odd count

At the cut of relative position 1 / 3^a the first crossing leaves
a bounded positive integer difference. After a odd inputs that difference
evolves by the ordinary shortcut map. Thus trajectories from a precisely
bounded finite set control the largest shared odd count.
-/

namespace Collatz.Cut

open Finset Function

/-- The least integer not below the real location 2^k / 3^a. -/
def ternary (a k : ℕ) := (2^k+3^a-1)/3^a

theorem ternary_le_iff {a k x : ℕ} :
    ternary a k ≤ x ↔ 2^k ≤ 3^a*x := by
  unfold ternary
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity), mul_comm (x+1), mul_add, mul_one]
  have : 0 < (3:ℕ)^a := by positivity
  omega

theorem lt_ternary_iff {a k x : ℕ} :
    x < ternary a k ↔ 3^a*x < 2^k := by
  rw [← not_le, ternary_le_iff, not_le]

theorem ternary_le (a k : ℕ) : ternary a k ≤ 2^k :=
  ternary_le_iff.mpr (Nat.le_mul_of_pos_left _ (by positivity))

def Small (a x : ℕ) : Prop := 0 < x ∧ 2^a*(x+1) < 3^a

def Resolves (a : ℕ) : Prop := ∀ x, Small a x → Reaches x

/-- The pointwise excess after restricting to labels with at least
55 percent odd inputs. -/
def excess (a k : ℕ) : ℕ :=
  ((shared k (ternary a k)).filter fun p => 11*k ≤ 20*p.2).card

theorem excess_eq (a k : ℕ) :
    ((Trace.jointImage k (ternary a k) k).filter fun p => 11*k ≤ 20*p.2).card =
      ((Trace.jointImage k 0 k).filter fun p => 11*k ≤ 20*p.2).card + excess a k :=
  translated_card k _ (ternary_le _ _) (fun s => 11*k ≤ 20*s)

private def Above (a q l y : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ 3^a*y = 3^q*2^l + D ∧ 2^q*(D+3^a) < 3^q*3^a

private theorem above_start {a q l y : ℕ} (hq : 0 < q) (hl : 3^q*2^l < 3^a*y)
    (hu : 2*(3^a*y) < 2*(3^q*2^l) + 3^a) : Above a q l y := by
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hl.le
  refine ⟨D,by omega,hD,?_⟩
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  calc
    _ = 2^p * (2*(D+3^a)) := by rw [pow_succ, mul_assoc]
    _ < 2^p * (3*3^a) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 3^p * (3*3^a) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) p)
    _ = _ := by rw [pow_succ, mul_assoc]

private theorem above_step {a q l y : ℕ} (ha : Above a q (l+1) y) :
    Above a (q+y%2) l (shortcut y) := by
  obtain ⟨D,hd,he,hb⟩ := ha
  let r := 3^(q+y%2)*2^l
  have hs : 2*(3^a*shortcut y) = 2*r + 3^(y%2)*D + 3^a*(y%2) := by
    have hv : 2*shortcut y = 3^(y%2)*y+y%2 := by
      rcases Nat.mod_two_eq_zero_or_one y with h|h <;> simp [shortcut,h] <;> omega
    rw [mul_left_comm, hv]
    dsimp only [r]
    rw [pow_add]
    calc
      _ = 3^(y%2)*(3^a*y) + 3^a*(y%2) := by ring
      _ = _ := by rw [he, pow_succ]; ring
  have hr : r < 3^a*shortcut y := by
    have : 0 < 3^(y%2)*D := by positivity
    omega
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le hr.le
  refine ⟨d, by omega, h, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · simp only [hy,pow_zero,one_mul,mul_zero,add_zero] at hs ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (2^q) (by omega)) hb
  · simp only [hy,pow_one,mul_one] at hs ⊢
    have hu : 2*(d+3^a) = 3*(D+3^a) := by omega
    rw [pow_succ, pow_succ, mul_assoc, hu]
    calc
      _ = 3*(2^q*(D+3^a)) := by ring
      _ < 3*(3^q*3^a) := by omega
      _ = _ := by ring

private theorem above_count {a q l y : ℕ} (ha : Above a q l y) (hq : q ≤ a) :
    q + oddInputs l y < a ∨
      ∃ z j : ℕ, Small a z ∧ j ≤ l ∧ q + oddInputs l y = a + oddInputs j z ∧
        shortcut^[l] y = 3^oddInputs j z + shortcut^[j] z := by
  induction l using Nat.strong_induction_on generalizing q y with
  | h l ih =>
    rcases hq.eq_or_lt with rfl | hq
    · obtain ⟨D, hd, he, hb⟩ := ha
      have hy : 2^l < y := Nat.lt_of_mul_lt_mul_left (show 3^q*2^l < 3^q*y by omega)
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hy.le
      rw [hz, mul_add] at he
      have hd' : D + 3^q = 3^q * (z+1) := by rw [mul_add, mul_one]; omega
      rw [hd', mul_left_comm] at hb
      refine Or.inr ⟨z,l,⟨by omega,Nat.lt_of_mul_lt_mul_left hb⟩,le_rfl,?_⟩
      rw [hz, add_comm (2^l), ← mul_one (2^l), oddInputs_lift, shortcut_lift, mul_one,
        add_comm (shortcut^[l] z)]
      exact ⟨rfl,rfl⟩
    · cases l with
      | zero => exact Or.inl (by simpa [oddInputs])
      | succ l =>
        have hq' : q+y%2 ≤ a := by omega
        have ht := ih l (by omega) (above_step ha) hq'
        rw [oddInputs,iterate_succ_apply]
        rcases ht with h | ⟨z,j,hz,hj,he,hs⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨z,j,hz,by omega,by omega,hs⟩

private theorem no_equal {a q l y : ℕ} (h : 3^a*y = 3^q*2^l) :
    3^a*shortcut^[l] y = 3^(q+oddInputs l y) := by
  induction l generalizing y with
  | zero => simpa [oddInputs] using h
  | succ l ih =>
    have hp : 3^a%2 = 1 := by rw [Nat.pow_mod]; simp
    have hm := congrArg (fun n => n%2) h
    simp only [pow_succ 2, ← mul_assoc, Nat.mul_mod _ y, hp, one_mul, Nat.mod_mod,
      Nat.mul_mod_left] at hm
    obtain ⟨z,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
    rw [mul_left_comm (3^a), pow_succ' 2, mul_left_comm (3^q)] at h
    rw [iterate_succ_apply, oddInputs, shortcut_even, Nat.mul_mod_right, add_zero]
    exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)

/-- The first crossing is strictly between the beginning and the last
step in the reverse index, with fewer than a odd steps completed. -/
theorem ternary_cross {a k : ℕ} (ha : 0 < a) {p : ℕ × ℕ} (hp : p ∈ shared k (ternary a k)) :
    ∃ i q u, i+1 < k ∧ q+1 < a ∧ Crossing k (3^a) (2^k) p i q u ∧
      3^(q+1)*2^(k-(i+1)) < 3^a*u ∧
      2*(3^a*u) < 2*(3^(q+1)*2^(k-(i+1)))+3^a := by
  obtain ⟨⟨x,hx,rfl⟩,y,hy,_,he⟩ := mem_shared.mp hp
  simp only [label, Prod.mk.injEq] at he
  have hr : 2^k < 3^a*y := by
    refine lt_of_le_of_ne (ternary_le_iff.mp hy) ?_
    intro h
    have hd : 3 ∣ 2^k := h.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
    have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow hd
    omega
  have hh : 2^k * 3^oddInputs k x < 3^a * 2^k * shortcut^[k] x := by
    rw [← he.1, ← he.2, mul_assoc]
    calc
      _ < 3^a*y * 3^oddInputs k y := Nat.mul_lt_mul_of_pos_right hr (by positivity)
      _ = 3^a*(3^oddInputs k y*y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Digit.homogeneous_le _ _)
  obtain ⟨i,hi,ho,hl,hu⟩ := first_cross (lt_ternary_iff.mp hx) hh.le
  obtain ⟨l,hl'⟩ := Nat.exists_eq_add_of_le hi
  let q := oddInputs (i+1) x
  let u := shortcut^[i+1] x
  have hq : 0 < q := by simp [q, count_succ, ho]
  have hs : 3^q*2^l < 3^a*u ∧ 2*(3^a*u) < 2*(3^q*2^l)+3^a := by
    change 2^k*3^q ≤ 3^a*2^(i+1)*u at hl
    change 3^a*2^(i+1)*u < 2^k*3^q+3^a*2^i at hu
    have eh : 2^k * 3^q = 2^i * (2*(3^q*2^l)) := by
      rw [hl', pow_add, pow_succ]
      ring
    have ev : 3^a * 2^(i+1) * u = 2^i * (2*(3^a*u)) := by rw [pow_succ]; ring
    rw [eh, ev] at hl
    rw [ev, eh, mul_comm (3^a) (2^i), ← mul_add] at hu
    have hc := Nat.le_of_mul_le_mul_left hl (by positivity)
    refine ⟨lt_of_le_of_ne (by omega) ?_, Nat.lt_of_mul_lt_mul_left hu⟩
    intro h
    have heq := no_equal h.symm
    have ht := Nat.lt_of_mul_lt_mul_left (show 2^k*3^oddInputs k x < 2^k*(3^a*shortcut^[k] x)
      by rw [mul_left_comm (2^k) (3^a), ← mul_assoc]; exact hh)
    rw [hl', oddInputs_add_steps, Nat.add_comm (i+1) l, iterate_add_apply] at ht
    exact (ne_of_lt ht) heq.symm
  have hm : q < a := by
    by_contra! h
    obtain ⟨r,hr'⟩ := Nat.exists_eq_add_of_le h
    rw [hr', pow_add, mul_assoc (3^a)] at hs
    have hv := Nat.lt_of_mul_lt_mul_left hs.1
    have h₂ := Nat.mul_le_mul_left (3^a) (show 3^r*2^l+1 ≤ u from hv)
    rw [mul_add, mul_one] at h₂
    omega
  have ht : 0 < l := by
    by_contra! he
    rw [show l = 0 by omega,pow_zero,mul_one] at hs
    have hv := Nat.pow_le_pow_right (by decide : 0 < 3) hm
    rw [pow_succ] at hv
    have h₁ : 0 < u := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hs.1)
    have h₂ := Nat.le_mul_of_pos_right (3^a) h₁
    omega
  have hq' : q = oddInputs i x + 1 := by simp [q,count_succ,ho]
  refine ⟨i,oddInputs i x,u,by omega,by omega,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · unfold u
      rw [iterate_succ_apply']
      exact odd_endpoint ho
    · exact second_odd ho
    · rw [← hq']
      exact hl
    · rw [← hq']
      exact hu
    · rw [label_add hi x, count_succ, ho]
  · rw [← hq',show k-(i+1) = l by omega]
    exact hs

/-- Packing inside a rectangle applies even when the cut parameter varies. -/
theorem linear_bound {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (shared k (ternary a k)).card ≤ k*a/3 := by
  have ht : (shared k (ternary a k)).card * 3 ≤ (range k ×ˢ range a).card := by
    apply packing (k := k) (a := 3^a) (b := 2^k)
    intro p hp
    obtain ⟨i,q,u,hi,hq,he,_⟩ := ternary_cross ha hp
    refine ⟨i,q,u,he,?_⟩
    intro t ht
    simp only [tiles,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp only [mem_product,mem_range] <;> omega
  rw [card_product,card_range,card_range] at ht
  omega

theorem linear_bound_pairs {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (shared k (ternary a k)).card ≤ k/2*(a-1) := by
  have h (p) (hp : p ∈ shared k (ternary a k)) :
      ∃ i q u, i+1 < k ∧ q+1 < a ∧ Crossing k (3^a) (2^k) p i q u := by
    obtain ⟨i,q,u,hi,hq,he,_⟩ := ternary_cross ha hp
    exact ⟨i,q,u,hi,hq,he⟩
  choose! i q u hs using h
  rw [← card_range (k/2),← card_range (a-1),← card_product]
  apply card_le_card_of_injOn (fun p => (i p / 2, q p))
  · intro p hp
    obtain ⟨hi,hq,_⟩ := hs p hp
    change (i p / 2, q p) ∈ range (k/2) ×ˢ range (a-1)
    simp only [mem_product,mem_range]
    omega
  · intro p hp p' hp' he
    have hi := (hs p hp).2.2
    have hj := (hs p' hp').2.2
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    rw [← he₂] at hj
    exact hi.same hj (by omega) (by omega)

/-- A shared charge reaching the a-th odd input is a fixed shift by a
of the charge from one of the bounded starts. -/
theorem reduce_exact {a k : ℕ} (ha : 0 < a) {p : ℕ × ℕ} (hp : p ∈ shared k (ternary a k)) :
    p.2 < a ∨ ∃ z j : ℕ, Small a z ∧ j ≤ k ∧ p.2 = a + oddInputs j z ∧
      p.1 = 3^oddInputs j z + shortcut^[j] z := by
  obtain ⟨i,q,u,hi,hq,hc,hl,hu⟩ := ternary_cross ha hp
  rw [hc.final]
  simp only
  have ht := above_start (Nat.succ_pos q) hl hu
  rcases above_count ht hq.le with h | ⟨z,j,hz,hj,h,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨z,j,hz,by omega,h,hs⟩

theorem reduce {a k : ℕ} (ha : 0 < a) {p : ℕ × ℕ} (hp : p ∈ shared k (ternary a k)) :
    p.2 < a ∨ ∃ z j : ℕ, Small a z ∧ j ≤ k ∧ p.2 = a + oddInputs j z := by
  rcases reduce_exact ha hp with h | ⟨z,j,hz,hj,h,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨z,j,hz,hj,h⟩

theorem Small.lt {a x : ℕ} (h : Small a x) : x < 3^a :=
  lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans h.2.le)

theorem small_count {a : ℕ} (hr : Resolves a) {x : ℕ} (hx : Small a x) (j : ℕ) :
    2*oddInputs j x ≤ j + (range (3^a)).sup (Clock.shortcutVisit 1) + 1 := by
  have hb : Clock.shortcutVisit 1 x ≤ (range (3^a)).sup (Clock.shortcutVisit 1) :=
    le_sup (f := Clock.shortcutVisit 1) (mem_range.mpr hx.lt)
  rcases le_or_gt (Clock.shortcutVisit 1 x) j with h | h
  · rw [Bias.split_at_hit ((reaches_iff_shortcut x).mp (hr x hx)) j h]
    have hc : Clock.oddVisit 1 x ≤ Clock.shortcutVisit 1 x := count_bound _ _
    have := (Bias.ones (j-Clock.shortcutVisit 1 x)).2.1
    omega
  · have := count_bound j x
    omega

/-- The first direction has a finite onset expressed in the largest
first-visit time through the tested height. -/
theorem excess_zero {a k : ℕ} (ha : 0 < a) (hr : Resolves a)
    (hk : 20*a + 10*(range (3^a)).sup (Clock.shortcutVisit 1) + 10 < k) :
    excess a k = 0 := by
  rw [excess, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  rcases reduce ha h₁ with h | ⟨z,j,hz,hj,h⟩
  · omega
  · have := small_count hr hz j
    omega

end Collatz.Cut
