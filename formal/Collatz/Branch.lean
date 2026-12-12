import Collatz.Predecessors

/-!
# The last odd input before the powers of two
-/

namespace Collatz.Branch

/-- Index zero corresponds to the terminal odd input 5. -/
def root : ℕ → ℕ
  | 0 => 5
  | j+1 => 4 * root j + 1

theorem root_eq (j : ℕ) : 3 * root j + 1 = 4^(j+2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j+1+2 = j+2+1 by omega, pow_succ, ← ih, root]
    omega

theorem root_odd (j : ℕ) : root j % 2 = 1 := by
  cases j <;> rw [root]
  omega

theorem root_le (j : ℕ) : j + 5 ≤ root j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [root]; omega

theorem root_injective : Function.Injective root := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro j
  rw [root]
  omega

theorem root_three (j : ℕ) : root j % 3 = (j+2) % 3 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [root]; omega

def Power (n : ℕ) : Prop := ∃ a : ℕ, n = 2^a

def Member (j n : ℕ) : Prop := ∃ k, shortcut^[k] n = root j

theorem root_nonpower (j : ℕ) : ¬Power (root j) := by
  rintro ⟨_ | a, ha⟩
  · have := root_le j
    rw [pow_zero] at ha
    omega
  · have := root_odd j
    rw [pow_succ] at ha
    omega

theorem root_step (j : ℕ) : shortcut (root j) = 2^(2*j+3) := by
  have he : (4:ℕ)^(j+2) = 2^(2*j+3)*2 := by
    rw [show (4:ℕ) = 2^2 by rfl, ← pow_mul, ← pow_succ]
    congr 1
  simp only [shortcut, root_odd, one_ne_zero, ↓reduceIte, root_eq, he,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem power_step {n : ℕ} (h : Power n) : Power (shortcut n) := by
  obtain ⟨_ | a, rfl⟩ := h
  · exact ⟨1, rfl⟩
  · exact ⟨a, by rw [pow_succ', shortcut_even]⟩

theorem power_reaches {n : ℕ} (h : Power n) : Reaches n := by
  obtain ⟨a,rfl⟩ := h
  induction a with
  | zero => exact reaches_one
  | succ a ih =>
    apply (reaches_shortcut _).mp
    rwa [pow_succ', shortcut_even]

theorem member_reaches {j n : ℕ} (h : Member j n) : Reaches n := by
  obtain ⟨k,hk⟩ := h
  apply (reaches_shortcut_iterate k n).mp
  rw [hk]
  exact (reaches_shortcut _).mp (power_reaches ⟨_,root_step _⟩)

theorem member_nonpower {j n : ℕ} (h : Member j n) : ¬ Power n := by
  intro hp
  obtain ⟨k,hk⟩ := h
  apply root_nonpower j
  rw [← hk]
  clear hk
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact power_step ih

theorem member_iterate {j n k : ℕ} (h : Member j (shortcut^[k] n)) : Member j n := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l+k, by rw [Function.iterate_add_apply, hl]⟩

private theorem two_mod_three (a : ℕ) : 2^a % 3 = a%2+1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ]; by_cases h : a % 2 = 0 <;> omega

theorem before_power {n : ℕ} (hn : ¬Power n) (hp : Power (shortcut n)) :
    ∃ j, n = root j := by
  obtain ⟨a,ha⟩ := hp
  by_cases he : n%2 = 0
  · simp only [shortcut, ite_eq_left he] at ha
    exact (hn ⟨a+1, by rw [pow_succ]; omega⟩).elim
  simp only [shortcut, ite_eq_right he] at ha
  have eq : 3*n+1 = 2^(a+1) := by rw [pow_succ]; omega
  have hm := two_mod_three (a+1)
  rw [← eq] at hm
  have hlo : 4 ≤ a+1 := by
    by_contra! h
    have : a+1 = 2 := by omega
    rw [this] at eq
    exact hn ⟨0, by norm_num at eq ⊢; omega⟩
  refine ⟨(a+1)/2-2,?_⟩
  have hf := root_eq ((a+1)/2-2)
  rw [show (4:ℕ) = 2^2 by rfl, ← pow_mul, show 2*((a+1)/2-2+2) = a+1 by omega,
    ← eq] at hf
  omega

theorem partition (n : ℕ) : Reaches n ↔ Power n ∨ ∃ j, Member j n := by
  constructor
  · intro hr
    obtain ⟨k,hk⟩ := (reaches_iff_shortcut n).mp hr
    clear hr
    induction k generalizing n with
    | zero => exact Or.inl ⟨0,hk⟩
    | succ k ih =>
      by_cases hp : Power n
      · exact Or.inl hp
      right
      rw [Function.iterate_succ_apply] at hk
      obtain h | ⟨j,hj⟩ := ih _ hk
      · obtain ⟨j,hj⟩ := before_power hp h
        exact ⟨j,0,hj⟩
      · exact ⟨j,member_iterate (k := 1) hj⟩
  · rintro (hp | ⟨_,hm⟩)
    · exact power_reaches hp
    · exact member_reaches hm

theorem root_unique {j l : ℕ} (h : Member j (root l)) : j = l := by
  obtain ⟨_ | k,hk⟩ := h
  · exact root_injective (Eq.symm hk)
  · exact (member_nonpower (n := shortcut (root l)) (j := j) ⟨k,hk⟩
      ⟨_,root_step _⟩).elim

theorem unique {j l n : ℕ} (hj : Member j n) (hl : Member l n) : j = l := by
  obtain ⟨a,ha⟩ := hj
  obtain ⟨b,hb⟩ := hl
  rcases le_total a b with h | h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm, Function.iterate_add_apply, ha] at hb
    exact (root_unique (j := l) ⟨c,hb⟩).symm
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm, Function.iterate_add_apply, hb] at ha
    exact root_unique ⟨c,ha⟩

theorem odd_visits {t : ℕ} (ht : t % 2 = 1) (n : ℕ) :
    ReachesTarget t n ↔ ∃ k, shortcut^[k] n = t := by
  constructor
  · rintro ⟨k,hk⟩
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      cases k with
      | zero => exact ⟨0,hk⟩
      | succ k =>
        suffices ∃ m, shortcut^[m] (shortcut n) = t by
          obtain ⟨m,hm⟩ := this
          exact ⟨m+1,hm⟩
        by_cases he : n%2 = 0
        · rw [show shortcut n = collatz n by simp [shortcut,collatz,he]]
          exact ih k (by omega) _ hk
        rw [shortcut_eq_two_steps he]
        cases k with
        | zero =>
          change collatz n = t at hk
          simp only [collatz,ite_eq_right he] at hk
          omega
        | succ k => exact ih k (by omega) _ hk
  · rintro ⟨k,hk⟩
    induction k generalizing n with
    | zero => exact ⟨0,hk⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨a,ha⟩ := ih _ hk
      by_cases he : n%2 = 0
      · rw [show shortcut n = collatz n by simp [shortcut,collatz,he]] at ha
        exact ⟨a+1,ha⟩
      · rw [shortcut_eq_two_steps he] at ha
        exact ⟨a+2,ha⟩

theorem member_target (j : ℕ) : Member j = ReachesTarget (root j) :=
  funext fun n => propext (odd_visits (root_odd j) n).symm

end Collatz.Branch
