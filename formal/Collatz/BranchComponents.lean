import Collatz.BranchApplication

/-!
# Countable additivity for a common cutoff
-/

namespace Collatz.Branch

open Collatz.Mean Finset Filter Topology
open scoped Classical

private theorem union_step {P : ℕ → ℕ → Prop} {B : ℕ}
    (hs : ∀ j n, B ≤ n → (P j (shortcut n) ↔ P j n)) (s : Finset ℕ) (n : ℕ) (hn : B ≤ n) :
    UnionOf P s (shortcut n) ↔ UnionOf P s n := by
  simp only [UnionOf, hs _ n hn]

/-- Finite truncation at a single sample, valid for any cover. -/
private theorem sample_cover {P : ℕ → ℕ → Prop} {Q : ℕ → Prop}
    (hc : ∀ n, Q n → ∃ j, P j n) (N : ℕ) :
    ∃ s : Finset ℕ, count Q N ≤ count (UnionOf P s) N := by
  let f := fun n => if h : Q n then Classical.choose (hc n h) else 0
  refine ⟨(range (N+1)).image f, count_mono ?_⟩
  intro n _ hn h
  refine ⟨f n, mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [show f n = Classical.choose (hc n h) by simp [f,h]]
  exact Classical.choose_spec (hc n h)

theorem countable {P : ℕ → ℕ → Prop} {a : ℕ → ℝ} {B : ℕ}
    (hs : ∀ j n, B ≤ n → (P j (shortcut n) ↔ P j n))
    (hd : ∀ j l n, P j n → P l n → j = l)
    (hp : ∀ j, HasDensity (P j) (a j)) :
    ∃ h, HasDensity (fun n => ∃ j, P j n) h ∧ HasSum a h := by
  let Q := fun n => ∃ j, P j n
  have hq (n : ℕ) (hn : B ≤ n) : Q (shortcut n) ↔ Q n := by
    simp only [Q, hs _ n hn]
  obtain ⟨h,_,hh⟩ := density Q B hq
  refine ⟨h,hh,sum_of_cover hp hd hh (fun j _ h => ⟨j,h⟩) ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := uniform_density B (ε/3) (by positivity)
  obtain ⟨s,hc⟩ := sample_cover (P := P) (Q := Q) (fun _ h => h) N
  have h := (abs_le.mp (hN N le_rfl _ hq _ hh)).1
  have h' := (abs_le.mp (hN N le_rfl _ (union_step hs s) _ (density_union hp hd s))).2
  have h'' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
    (Nat.cast_nonneg (α := ℝ) N)
  exact ⟨s,by linarith⟩

/-- Two ordinary orbits meet, possibly at different times. -/
def Join (n m : ℕ) : Prop := ∃ i k, collatz^[i] n = collatz^[k] m

theorem join_step (n m : ℕ) : Join (collatz n) m ↔ Join n m := by
  constructor
  · rintro ⟨i,k,he⟩
    exact ⟨i+1,k,he⟩
  · rintro ⟨_ | i,k,he⟩
    · change n = collatz^[k] m at he
      exact ⟨0,k+1,by rw [Function.iterate_succ_apply', ← he]; rfl⟩
    · exact ⟨i,k,he⟩

theorem join_self (n : ℕ) : Join n n := ⟨0,0,rfl⟩

private theorem has_join (n : ℕ) : ∃ m, Join n m := ⟨n,join_self n⟩

/-- The least starting value in the whole component of n. -/
noncomputable def least (n : ℕ) : ℕ := Nat.find (has_join n)

theorem least_join (n : ℕ) : Join n (least n) := Nat.find_spec (has_join n)

theorem least_le (n : ℕ) : least n ≤ n := Nat.find_min' (has_join n) (join_self n)

theorem least_step (n : ℕ) : least (collatz n) = least n :=
  le_antisymm (Nat.find_min' (has_join _) ((join_step n _).mpr (least_join n)))
    (Nat.find_min' (has_join _) ((join_step n _).mp (least_join _)))

theorem least_shortcut (n : ℕ) : least (shortcut n) = least n := by
  by_cases h : n%2 = 0
  · rw [show shortcut n = collatz n by simp [shortcut,collatz,h],least_step]
  rw [shortcut_eq_two_steps h,least_step,least_step]

theorem least_iter (n i : ℕ) : least (collatz^[i] n) = least n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',least_step,ih]

theorem join_iff {n m : ℕ} : Join n m ↔ least n = least m := by
  constructor
  · rintro ⟨i,k,h⟩
    rw [← least_iter n i,h,least_iter]
  intro he
  obtain ⟨i,k,h⟩ := least_join n
  obtain ⟨j,l,h'⟩ := least_join m
  rw [he] at h
  exact ⟨l+i,k+j,by rw [Function.iterate_add_apply,Function.iterate_add_apply,h,h',
    ← Function.iterate_add_apply,← Function.iterate_add_apply, Nat.add_comm l]⟩

private theorem iter_zero (n i : ℕ) : collatz^[i] n = 0 ↔ n = 0 := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,ih]
    unfold collatz
    split <;> omega

theorem least_pos {n : ℕ} (hn : 0 < n) : 0 < least n := by
  obtain ⟨i,k,h⟩ := least_join n
  by_contra! h'
  have := (iter_zero n i).mp (h.trans ((iter_zero _ k).mpr (by omega)))
  omega

theorem least_one (n : ℕ) : least n = 1 ↔ Reaches n := by
  have he : least 1 = 1 := le_antisymm (least_le _) (least_pos (by decide))
  conv_lhs => rhs; rw [← he]
  rw [← join_iff]
  constructor
  · rintro ⟨i,k,h⟩
    apply reaches_of_iterate (k := i)
    rw [h]
    clear h
    induction k with
    | zero => exact reaches_one
    | succ k ih => rw [Function.iterate_succ_apply',reaches_collatz]; exact ih
  · rintro ⟨i,h⟩
    exact ⟨i,0,h⟩

def Component (m n : ℕ) : Prop := least n = m

theorem component_pos {m : ℕ} (hm : 0 < m) (he : least m = m) :
    PositiveLowerDensity (Component m) := by
  obtain ⟨t,ht,h⟩ : ∃ t, ¬3 ∣ t ∧ ReachesTarget t m := by
    by_cases hr : Reaches m
    · exact ⟨1,by decide,hr⟩
    obtain ⟨t,_,ht,_,hk⟩ := exists_failure_target hm hr
    exact ⟨t,ht,hk⟩
  apply Collatz.density_mono (target_positive_density ht)
  rintro n ⟨i,hi⟩
  obtain ⟨k,hk⟩ := h
  exact (join_iff.mp ⟨i,k,hi.trans hk.symm⟩).trans he

private theorem nonempty {m : ℕ} {x : ℝ} (hx : HasDensity (Component m) x) (hp : 0 < x) :
    0 < m ∧ least m = m := by
  obtain ⟨N,hN⟩ := (hx.eventually (lt_mem_nhds hp)).exists
  have h : 0 < count (Component m) N := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hN
  obtain ⟨n,hn⟩ := card_pos.mp h
  obtain ⟨hl,_,he⟩ := mem_anchors.mp hn
  change least n = m at he
  exact ⟨he ▸ least_pos hl,by rw [← he]; exact (join_iff.mp (least_join n)).symm⟩

private theorem all_components : HasDensity (fun n => ∃ j, Component j n) 1 := by
  have hc (N : ℕ) : count (fun n => ∃ j, Component j n) N = N := by
    simp [count,anchors,Component]
  unfold HasDensity
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [hc,div_self (by positivity : (N:ℝ) ≠ 0)]

theorem component_law :
    ∃ a : ℕ → ℝ, HasSum a 1 ∧ HasDensity Reaches (a 1) ∧
      (∀ m, HasDensity (Component m) (a m)) ∧
      ∀ m, 0 < a m ↔ 0 < m ∧ least m = m := by
  have hs (m n : ℕ) (_ : 0 ≤ n) : Component m (shortcut n) ↔ Component m n := by
    rw [Component,least_shortcut,Component]
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice
    (fun m => density _ _ (hs m))
  have hd := fun m => (ha m).2
  obtain ⟨h,hh,hsum⟩ := countable hs
    (fun _ _ _ he he' => Eq.trans (Eq.symm he) he') hd
  have he := tendsto_nhds_unique hh all_components
  have ho : Component 1 = Reaches := funext fun n => propext (least_one n)
  exact ⟨a,he ▸ hsum,ho ▸ hd 1,hd,
    fun m => ⟨nonempty (hd m), fun h => (hd m).pos (component_pos h.1 h.2)⟩⟩

theorem component_tail (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
    (∀ m, HasDensity (Component m) (a m)) →
    1 - (∑ m ∈ range (2^R+1), a m) ∈ Set.Icc (0:ℝ) (K*r^R) := by
  let c := r / (9659067/10000000)
  have hc : 1 < c := by dsimp [c]; linarith
  obtain ⟨K,hK,h⟩ := limiting_landing c hc
  refine ⟨K,hK,?_⟩
  intro R hR a ha
  have ht := density_union ha (fun _ _ _ he he' => Eq.trans (Eq.symm he) he') (range (2^R+1))
  obtain ⟨l,_,hl⟩ := landing_density R ∅
  refine ⟨sub_nonneg.mpr (density_mono ht all_components
    (fun _ _ ⟨_,_,hm⟩ => ⟨_,hm⟩)),?_⟩
  have he : 1 ≤ (∑ m ∈ range (2^R+1), a m) + l := by
    apply density_cover all_components ht hl
    intro n _ _
    by_cases hm : least n ≤ 2^R
    · exact Or.inl ⟨least n,mem_range.mpr (by omega),rfl⟩
    right
    intro i hi
    have he : least (shortcut^[i] n) = least n := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',least_shortcut,ih]
    have hl' := (least_le _).trans hi.1
    rw [he] at hl'
    exact (hm hl').elim
  have hu := h R hR _ l hl
  simp only [card_empty,Nat.cast_zero,zero_div,add_zero,mul_assoc,← mul_pow] at hu
  rw [show c*(9659067/10000000) = r by dsimp [c]; ring] at hu
  linarith

end Collatz.Branch
