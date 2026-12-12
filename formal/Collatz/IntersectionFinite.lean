import Collatz.IntersectionBase

/-!
# Comparing a bounded first landing and intersection of two paths

A shortcut may bypass some ordinary states. It never bypasses a first
entrance into a lower interval. Once a path has entered the interval,
if it will enter again after a meeting then the waiting time from the
meeting is bounded by the largest finite return delay from a low state.
-/

namespace Collatz.Intersection

open Finset Function

variable {f g : ℕ → ℕ}

private theorem ordinary_low {k R n : ℕ} (h : collatz^[k] n ≤ 2^R) :
    Enter shortcut R k n := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => exact ⟨0,le_rfl,h⟩
    | succ k =>
      have hw : Enter shortcut R k (shortcut n) ∨ n ≤ 2^R := by
        by_cases he : n % 2 = 0
        · rw [show shortcut n = collatz n by simp [shortcut,collatz,he]]
          exact .inl (ih k (by omega) h)
        rw [shortcut_eq_two_steps he]
        cases k with
        | zero =>
          change collatz n ≤ 2^R at h
          rw [collatz,ite_eq_right he] at h
          exact .inr (by omega)
        | succ k =>
          obtain ⟨j,hj,hu⟩ := ih k (by omega) (n := collatz (collatz n)) h
          exact .inl ⟨j,by omega,hu⟩
      rcases hw with ⟨j,hj,hu⟩ | h'
      · exact ⟨j+1,by omega,hu⟩
      exact ⟨0,by omega,h'⟩

private theorem shortcut_low {R k n : ℕ} (hf : Allowed f) (h : Enter f R k n) :
    Enter shortcut R k n := by
  rcases hf with rfl|rfl
  · exact h
  obtain ⟨i,hi,ht⟩ := h
  obtain ⟨j,hj,hu⟩ := ordinary_low ht
  exact ⟨j,hj.trans hi,hu⟩

private theorem change_clock {R k n : ℕ} (hf : Allowed f) (hg : Allowed g)
    (h : Enter f R k n) : Enter g R (2*k) n := by
  obtain ⟨i,hi,ht⟩ := shortcut_low hf h
  rcases hg with rfl|rfl
  · exact ⟨i,by omega,ht⟩
  have hb (i n : ℕ) : oddInputs i n ≤ i := by
    induction i generalizing n with
    | zero => exact le_rfl
    | succ i ih =>
      rw [oddInputs]
      have := ih (shortcut n)
      omega
  exact ⟨i+oddInputs i n,by have := hb i n; omega,by rw [Deadline.exact_time]; exact ht⟩

theorem enter_iff (hf : Allowed f) (R n : ℕ) : (∃ k, Enter f R k n) ↔ Lands R n := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,_,hi⟩ := shortcut_low hf hk
    exact ⟨i,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨_,change_clock (f := shortcut) (.inl rfl) hf (k := i) ⟨i,le_rfl,hi⟩⟩

private theorem shortcut_first {R n : ℕ} (hn : 2^R < n) (h : Lands R n) :
    Lands R (shortcut n) ∧ first R n = first R (shortcut n) := by
  have hh := first_hit h
  have he := first_eq hh
  generalize firstIndex R n = k at hh he
  cases k with
  | zero => exact False.elim (hn.not_ge hh.1)
  | succ k =>
    have ht : Descent.FirstHit R (shortcut n) k :=
      ⟨hh.1,fun j hj => hh.2 (j+1) (by omega)⟩
    exact ⟨⟨k,ht.1⟩,he.trans (first_eq ht).symm⟩

private theorem next_first {R n : ℕ} (hf : Allowed f) (hn : 2^R < n) (h : Lands R n) :
    Lands R (f n) ∧ first R n = first R (f n) := by
  have hs := shortcut_first hn h
  rcases hf with rfl|rfl
  · exact hs
  by_cases he : n%2 = 0
  · rw [show collatz n = shortcut n by simp [shortcut,collatz,he]]
    exact hs
  have hl : 2^R < collatz n := by rw [collatz,ite_eq_right he]; omega
  have hi : shortcut (collatz n) = shortcut n := by simp [shortcut,collatz,he]; omega
  have ht : Lands R (collatz n) := by
    obtain ⟨i,hu⟩ := hs.1
    exact ⟨i+1,by rw [iterate_succ_apply,hi]; exact hu⟩
  have hw := (shortcut_first hl ht).2
  rw [hi] at hw
  exact ⟨ht,hs.2.trans hw.symm⟩

private theorem before_first {R n i : ℕ} (hf : Allowed f) (h : Lands R n)
    (hne : ¬ Enter f R i n) :
    Lands R (f^[i] n) ∧ first R n = first R (f^[i] n) := by
  induction i generalizing n with
  | zero => exact ⟨h,rfl⟩
  | succ i ih =>
    have hn : 2^R < n := lt_of_not_ge (fun hl => hne ⟨0,by omega,hl⟩)
    obtain ⟨hs,he⟩ := next_first hf hn h
    have ht : ¬ Enter f R i (f n) := by
      rintro ⟨j,hj,hb⟩
      exact hne ⟨j+1,by omega,hb⟩
    obtain ⟨hl,hh⟩ := ih hs ht
    exact ⟨hl,he.trans hh⟩

/-- Uniform delay from any point between an earlier and a later entry. -/
private theorem return_delay (hf : Allowed f) (R : ℕ) :
    ∃ A : ℕ, ∀ i n : ℕ, Enter f R i n → Lands R (f^[i] n) → Enter f R A (f^[i] n) := by
  have hx (x : ℕ) : ∃ k : ℕ, Lands R (f x) → Enter f R k (f x) := by
    by_cases h : Lands R (f x)
    · obtain ⟨k,hk⟩ := (enter_iff hf _ _).mpr h
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using hx
  let A := ∑ u ∈ range (2^R+1), a u
  have hb (x : ℕ) (hx : x ≤ 2^R) (hl : Lands R (f x)) : Enter f R A (f x) := by
    have hu : a x ≤ A := single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hx))
    obtain ⟨s,hs,h⟩ := ha x hl
    exact ⟨s,hs.trans hu,h⟩
  refine ⟨A,?_⟩
  intro i n
  induction i with
  | zero =>
    rintro ⟨j,hj,h⟩ _
    exact ⟨j,by omega,h⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    rintro ⟨j,hj,h⟩ hl
    by_cases hp : f^[i] n ≤ 2^R
    · exact hb _ hp hl
    rcases eq_or_lt_of_le hj with rfl|hj
    · rw [iterate_succ_apply'] at h
      exact ⟨0,Nat.zero_le _,h⟩
    have hh : Lands R (f^[i] n) := by
      obtain ⟨_,t,_,ht⟩ := (enter_iff hf _ _).mpr hl
      exact (enter_iff hf _ _).mp ⟨t+1,t+1,le_rfl,ht⟩
    obtain ⟨_ | t,ht,hu⟩ := ih ⟨j,by omega,h⟩ hh
    · exact (hp hu).elim
    exact ⟨t,by omega,hu⟩

private theorem least_along (hf : Allowed f) (i n : ℕ) : Branch.least (f^[i] n) = Branch.least n := by
  rcases hf with rfl|rfl
  · rw [← Deadline.exact_time, Branch.least_iter]
  exact Branch.least_iter n i

private theorem reaches_both {u n : ℕ} (hf : Allowed f) (hu : u%6 ≠ 4)
    (h : ReachesTarget u n) : ∃ i, f^[i] n = u := by
  rcases hf with rfl|rfl
  · exact (Clock.reachesTarget_iff_shortcut u n hu).mp h
  exact h

private theorem eventually_meet (hf : Allowed f) (hg : Allowed g)
    {x y : ℕ} (he : Branch.least x = Branch.least y) :
    ∃ r : ℕ, Intersect f g r r x y := by
  have hw : ∃ u, u%6 ≠ 4 ∧ ReachesTarget u x ∧ ReachesTarget u y := by
    obtain ⟨i,j,h⟩ := Branch.join_iff.mpr he
    by_cases hu : collatz^[i] x % 6 = 4
    · have hb : collatz (collatz^[i] x) % 6 ≠ 4 := by
        rw [collatz]
        split <;> omega
      exact ⟨_,hb,⟨i+1,by rw [iterate_succ_apply']⟩,
        ⟨j+1,by rw [iterate_succ_apply',h]⟩⟩
    exact ⟨_,hu,⟨i,rfl⟩,⟨j,h.symm⟩⟩
  obtain ⟨u,hu,hx,hy⟩ := hw
  obtain ⟨i,hi⟩ := reaches_both hf hu hx
  obtain ⟨j,hj⟩ := reaches_both hg hu hy
  exact ⟨i+j,i,by omega,j,by omega,hi.trans hj.symm⟩

private theorem low_meet (hf : Allowed f) (hg : Allowed g) (R : ℕ) :
    ∃ B : ℕ, ∀ x y : ℕ, x ≤ 2^R → y ≤ 2^R → Branch.least x = Branch.least y →
      Intersect f g B B x y := by
  have hx (x y : ℕ) : ∃ r : ℕ, Branch.least x = Branch.least y → Intersect f g r r x y := by
    by_cases he : Branch.least x = Branch.least y
    · obtain ⟨r,hr⟩ := eventually_meet hf hg he
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose r hr using hx
  let S := range (2^R+1)
  refine ⟨∑ x ∈ S, ∑ y ∈ S, r x y,?_⟩
  intro x y hx hy he
  have hm : r x y ≤ ∑ i ∈ S, ∑ j ∈ S, r i j :=
    (single_le_sum (f := r x) (fun _ _ => Nat.zero_le _)
      (show y ∈ S from mem_range.mpr (Nat.lt_succ_of_le hy))).trans
      (single_le_sum (f := fun i => ∑ j ∈ S, r i j) (fun _ _ => Nat.zero_le _)
        (show x ∈ S from mem_range.mpr (Nat.lt_succ_of_le hx)))
  obtain ⟨i,hi,j,hj,h⟩ := hr x y he
  exact ⟨i,hi.trans hm,j,hj.trans hm,h⟩

/-- Once both paths have entered a fixed finite interval, equality of component
labels guarantees a meeting with a bounded extra delay. In the opposite
direction an early meeting either forces equal first landings, or both paths
enter the interval with a bounded extra delay. -/
theorem finite_comparison (hf : Allowed f) (hg : Allowed g) (R : ℕ) :
    ∃ M : ℕ, ∀ k l x y : ℕ, 0 < x → 0 < y →
      (Branch.least x = Branch.least y → Enter f R k x → Enter g R l y →
        Intersect f g (k+M) (l+M) x y) ∧
      (Lands R x → Lands R y → Intersect f g k l x y →
        first R x = first R y ∨
          (Enter f R (k+M) x ∧ Enter g R (l+M) y ∧ Branch.least x = Branch.least y)) := by
  obtain ⟨A,ha⟩ := return_delay hf R
  obtain ⟨B,hb⟩ := return_delay hg R
  obtain ⟨C,hc⟩ := low_meet hf hg R
  refine ⟨2*A+2*B+C,?_⟩
  intro k l x y _ _
  constructor
  · rintro he ⟨i,hi,hx⟩ ⟨j,hj,hy⟩
    have hs : Branch.least (f^[i] x) = Branch.least (g^[j] y) := by
      rw [least_along hf,least_along hg,he]
    obtain ⟨a,h₁,b,h₂,hh⟩ := hc _ _ hx hy hs
    exact ⟨a+i,by omega,b+j,by omega,by rw [iterate_add_apply,iterate_add_apply,hh]⟩
  rintro hx hy ⟨i,hi,j,hj,h⟩
  have hs : Branch.least x = Branch.least y := by
    rw [← least_along hf i x, h, least_along hg]
  by_cases hu : Enter f R i x
  · right
    refine ⟨?_,?_,hs⟩
    · obtain ⟨s,hs,ht⟩ := hu
      exact ⟨s,by omega,ht⟩
    by_cases hv : Enter g R j y
    · obtain ⟨s,hs,ht⟩ := hv
      exact ⟨s,by omega,ht⟩
    have ha' := (before_first hg hy hv).1
    rw [← h] at ha'
    have he := change_clock hf hg (ha i x hu ha')
    rw [h] at he
    obtain ⟨t,ht,he⟩ := he
    exact ⟨t+j,by omega,by rw [iterate_add_apply]; exact he⟩
  obtain ⟨hw,hl⟩ := before_first hf hx hu
  rw [h] at hw hl
  by_cases hv : Enter g R j y
  · right
    have he := change_clock hg hf (hb j y hv hw)
    rw [← h] at he
    obtain ⟨t,ht,he⟩ := he
    obtain ⟨s,hS,hv⟩ := hv
    exact ⟨⟨t+i,by omega,by rw [iterate_add_apply]; exact he⟩,⟨s,by omega,hv⟩,hs⟩
  exact .inl (hl.trans (before_first hg hy hv).2.symm)

end Collatz.Intersection
