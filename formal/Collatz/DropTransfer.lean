import Collatz.Parity
import Collatz.DropVerify

/-!
# From verified binary classes to convergence

The table covers one eight-step prefix and each leaf uses it for
subsequent jumps. The lifting identities below justify both uses.
-/

namespace Collatz.Drop

open Function
private theorem slope_eq (n : ℕ) : slope n = (mulTable >>> (13*(n%256))) % 8192 := rfl
private theorem value_eq (n : ℕ) : value n = (addTable >>> (13*(n%256))) % 8192 := rfl
private theorem jump_eq (n : ℕ) : jump n = value n + slope n * (n/256) := rfl
private theorem step_eq (y : ℕ) :
    step y = if y % 2 = 0 then y / 2 else (3*y+1)/2 := by
  unfold step
  change (bif (y % 2 == 0) then y / 2 else (3*y+1)/2) = _
  rcases Nat.mod_two_eq_zero_or_one y with h|h <;> simp [h]
private theorem next_eq (y b : ℕ) : next y b = if y % 2 = 0 then b else 3*b := by
  unfold next
  change (bif (y % 2 == 0) then b else 3*b) = _
  rcases Nat.mod_two_eq_zero_or_one y with h|h <;> simp [h]
private theorem leaf_succ (x y k : ℕ) : leaf x y (k+1) =
    (Nat.blt y x || leaf x (jump y) k) := rfl
private theorem tree_zero (x a y b : ℕ) : tree x a y b 0 = ((x % 3 == 2) || leaf x y 64) := rfl
private theorem tree_succ (x a y b k : ℕ) : tree x a y b (k+1) =
    ((Nat.blt y x && Nat.ble b a) ||
      (tree x (2*a) (step y) (next y b) k &&
       tree (x+a) (2*a) (step (y+b)) (next (y+b) b) k)) := rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ i : Fin 256,
    value i.val = shortcut^[8] i.val ∧ slope i.val = 3^oddInputs 8 i.val := by
  decide +kernel

private theorem lookup (n : ℕ) :
    jump n = shortcut^[8] n ∧ slope n = 3 ^ oddInputs 8 n := by
  have h := checked ⟨n%256,Nat.mod_lt _ (by decide)⟩
  have hv : value n = shortcut^[8] (n%256) := by
    simpa only [value_eq,Nat.mod_mod] using h.1
  have hs : slope n = 3 ^ oddInputs 8 (n%256) := by
    simpa only [slope_eq,Nat.mod_mod] using h.2
  have he : n%256 + 2^8 * (n/256) = n := Nat.mod_add_div _ _
  have h₁ := shortcut_lift 8 (n%256) (n/256)
  have h₂ := oddInputs_lift 8 (n%256) (n/256)
  rw [he] at h₁ h₂
  rw [jump_eq,hv,hs,h₁,h₂]
  exact ⟨rfl,rfl⟩

private theorem step_spec (y b j : ℕ) :
    shortcut (y + 2*(b*j)) = step y + next y b * j := by
  rw [shortcut_add_two_mul]
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;>
    simp [step_eq,next_eq,shortcut,h,mul_assoc]

private theorem leaf_spec {k x y : ℕ} (h : leaf x y k = true) :
    ∃ t, shortcut^[t] y < x := by
  induction k generalizing y with
  | zero => simp [leaf] at h
  | succ k ih =>
    rw [leaf_succ,Bool.or_eq_true,Nat.blt_eq] at h
    rcases h with hl|hh
    · exact ⟨0,hl⟩
    obtain ⟨t,ht⟩ := ih hh
    rw [(lookup y).1,← iterate_add_apply] at ht
    exact ⟨_,ht⟩

private theorem tree_spec {k x a y b : ℕ} (h : tree x a y b k = true)
    (j : ℕ) (hj : j < 2^k) :
    (x+a*j)%3 = 2 ∨ ∃ t, shortcut^[t] (y+b*j) < x+a*j := by
  induction k generalizing x a y b j with
  | zero =>
    rw [tree_zero,Bool.or_eq_true,beq_iff_eq] at h
    have hz : j = 0 := by simpa using hj
    rw [hz,mul_zero,mul_zero,add_zero,add_zero]
    exact h.imp_right leaf_spec
  | succ k ih =>
    rw [tree_succ,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
        Bool.and_eq_true] at h
    rcases h with hh|⟨he,ho⟩
    · exact .inr ⟨0,Nat.add_lt_add_of_lt_of_le hh.1 (Nat.mul_le_mul_right _ hh.2)⟩
    have hu : j/2 < 2^k := by rw [pow_succ] at hj; omega
    rcases Nat.mod_two_eq_zero_or_one j with hj'|hj'
    · have hx : x+a*j = x+2*a*(j/2) := by
        rw [mul_comm 2 a,mul_assoc,show 2*(j/2)=j by omega]
      have hy : y+b*j = y+2*(b*(j/2)) := by
        rw [mul_left_comm 2 b,show 2*(j/2)=j by omega]
      rw [hx,hy]
      rcases ih he _ hu with hv|⟨t,ht⟩
      · exact .inl hv
      exact .inr ⟨t+1,by rw [iterate_succ_apply,step_spec]; exact ht⟩
    have hx : x+a*j = x+a+2*a*(j/2) := by
      rw [mul_comm 2 a,mul_assoc,add_assoc,
        show a+a*(2*(j/2))=a*(1+2*(j/2)) by rw [mul_add,mul_one],
        show 1+2*(j/2)=j by omega]
    have hy : y+b*j = y+b+2*(b*(j/2)) := by
      rw [mul_left_comm 2 b,add_assoc,
        show b+b*(2*(j/2))=b*(1+2*(j/2)) by rw [mul_add,mul_one],
        show 1+2*(j/2)=j by omega]
    rw [hx,hy]
    rcases ih ho _ hu with hv|⟨t,ht⟩
    · exact .inl hv
    exact .inr ⟨t+1,by rw [iterate_succ_apply,step_spec]; exact ht⟩

private theorem short_lift {x y a b k : ℕ} (h : short x y a b k = true) (j : ℕ) :
    ∃ t, shortcut^[t] (y + b * (2^k * j)) < x + a * (2^k * j) := by
  induction k generalizing y a b with
  | zero => simp [short] at h
  | succ k ih =>
    rw [short,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
    have hh : ∃ t, shortcut^[t] (step y + next y b * (2^k * j)) <
        x + 2*a*(2^k*j) := by
      rcases h with he | hh
      · exact ⟨0,Nat.add_lt_add_of_lt_of_le he.1 (Nat.mul_le_mul_right _ he.2)⟩
      exact ih hh
    obtain ⟨t,ht⟩ := hh
    refine ⟨t+1,?_⟩
    rw [iterate_succ_apply,pow_succ',mul_assoc,mul_left_comm b 2,step_spec,
      mul_left_comm a 2,← mul_assoc 2 a]
    exact ht

private theorem short_spec {x : ℕ} (h : short x x 1 1 8 = true) (j : ℕ) :
    ∃ t, shortcut^[t] (x + 256 * j) < x + 256*j := by
  simpa only [one_mul,show (2:ℕ)^8 = 256 by decide] using short_lift h j

private theorem sweep_spec {l k w : ℕ} (h : sweep l k w = true)
    (i : ℕ) (hi : i < 2^w) : branch (l+i) k = true := by
  induction w generalizing l i with
  | zero =>
    have hh : i = 0 := by simpa using hi
    rw [hh,add_zero]
    exact h
  | succ w ih =>
    rw [sweep,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hv : i < 2^w
    · exact ih h.1 i hv
    rw [show l+i=l+2^w+(i-2^w) by omega]
    exact ih h.2 _ (by omega)

private theorem branch_spec {k n : ℕ} (h : ∀ r : Fin 256, branch r.val k = true)
    (hn : 2 ≤ n) (hu : n < 2+256*2^k) :
    n%3 = 2 ∨ ∃ t, shortcut^[t] n < n := by
  let r : Fin 256 := ⟨(n-2)%256,Nat.mod_lt _ (by decide)⟩
  let j := (n-2)/256
  have hj : j < 2^k := by unfold j; omega
  have he : r.val+2+256*j = n := by unfold r j; dsimp only; omega
  have hv := h r
  rw [branch,Bool.or_eq_true] at hv
  rcases hv with h₀ | h₀
  · have he' := short_spec h₀ j
    rw [he] at he'
    exact .inr he'
  have hl : jump (r.val+2) + slope (r.val+2)*j = shortcut^[8] n := by
    rw [(lookup _).1,(lookup _).2,← shortcut_lift]
    exact congrArg (shortcut^[8]) he
  have ht := tree_spec h₀ j hj
  rw [he,hl] at ht
  rcases ht with h'|⟨t,ht⟩
  · exact .inl h'
  exact .inr ⟨t+8,by rw [iterate_add_apply]; exact ht⟩

private theorem lift {k : ℕ} (h : ∀ r : Fin 256, branch r.val k = true)
    {n : ℕ} (hn : 0 < n) (hu : n < 2+256*2^k) : Reaches n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact he.symm ▸ reaches_one
    rcases branch_spec h (by omega : 2 ≤ n) hu with hp|⟨t,ht⟩
    · let z := 2*(n/3)+1
      have hs : shortcut z = n := by unfold shortcut z; split <;> omega
      rw [← hs,reaches_shortcut]
      exact ih z (by unfold z; omega) (by unfold z; omega) (by unfold z; omega)
    have hv : 0 < shortcut^[t] n := by
      clear ht
      induction t with
      | zero => exact hn
      | succ i hi => rw [iterate_succ_apply']; exact shortcut_pos hi
    exact (reaches_shortcut_iterate t n).mp (ih _ ht hv (ht.trans hu))

private theorem blocks (i : Fin 256) : branch i.val 16 = true := by
  simpa using sweep_spec verified i.val i.isLt

/-- Each supplied start has a positive predecessor below it or a strict drop. -/
theorem checked_drop {n : ℕ} (hn : 2 ≤ n) (hu : n < 16777218) :
    n%3 = 2 ∨ ∃ t, shortcut^[t] n < n :=
  branch_spec blocks hn hu

theorem reaches_checked {n : ℕ} (hn : 0 < n) (hu : n < 16777218) : Reaches n :=
  lift blocks hn hu

/-- Every checked start above one eventually drops strictly below itself. -/
theorem first_drop {n : ℕ} (hn : 2 ≤ n) (hu : n < 16777218) :
    ∃ t, shortcut^[t] n < n := by
  obtain ⟨t,ht⟩ := (reaches_iff_shortcut n).mp (reaches_checked (by omega) hu)
  exact ⟨t, ht.trans_lt (show 1 < n by omega)⟩

end Collatz.Drop
