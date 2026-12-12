import Collatz.CarryEndpoint

/-!
# The exact inverse threshold for finite tables at ordinary odd roots
-/

namespace Collatz.Carry

open Finset Filter Topology
open scoped Classical

/-- A concrete array of n inverse labels and n+1 visited units. -/
def TablePath (n s x : ℕ) : Prop :=
  ∃ y e : ℕ → ℕ, y 0 = x ∧ (∀ i ≤ n, y i % 3 ≠ 0) ∧
    (∀ i < n, 0 < e i ∧ 2^(e i)*y i = 3*y (i+1)+1) ∧
    ∑ i ∈ range n, e i ≤ s

theorem within_unit {n s x : ℕ} (h : Within n s x) : x % 3 ≠ 0 := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨e,y,_,_,he,_⟩ := h
    intro hx
    have hh : 3 ∣ 2^e*x := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hx) _
    rw [he] at hh
    have := Nat.mod_eq_zero_of_dvd hh
    omega

theorem tablePath_iff (n s x : ℕ) : TablePath n s x ↔ Within n s x := by
  induction n generalizing s x with
  | zero =>
    constructor
    · rintro ⟨y,e,rfl,h,_⟩
      exact h 0 le_rfl
    · intro h
      exact ⟨fun _ => x,fun _ => 1,rfl,fun _ _ => h,fun i hi => by omega,by simp⟩
  | succ n ih =>
    constructor
    · rintro ⟨y,e,rfl,hy,he,hs⟩
      rw [sum_range_succ'] at hs
      refine ⟨e 0,y 1,(he 0 (by omega)).1,by omega,(he 0 (by omega)).2,?_⟩
      exact (ih _ _).mp ⟨fun i => y (i+1),fun i => e (i+1),rfl,
        fun i hi => hy _ (by omega),fun i hi => he _ (by omega),by dsimp; omega⟩
    · intro h
      have hx := within_unit h
      obtain ⟨a,z,ha,ha',he,hz⟩ := h
      obtain ⟨y,e,hy,hu,hp,hs⟩ := (ih _ _).mpr hz
      refine ⟨(fun i => Nat.casesOn i x y),(fun i => Nat.casesOn i a e),rfl,?_,?_,?_⟩
      · rintro (_|i) hi
        · exact hx
        · exact hu i (by omega)
      · rintro (_|i) hi
        · exact ⟨ha,by simpa [hy] using he⟩
        · exact hp i (by omega)
      · rw [sum_range_succ']
        change (∑ i ∈ range n, e i) + a ≤ s
        omega

theorem table_transfer {x y n s : ℕ} (hy : y ≡ x [MOD 3^(n+1)])
    (h : Within n s x) : Within n s y := by
  obtain ⟨w,hw,rfl,hs,z,hz,he⟩ := code_of_within h
  have hc := hy.mul_left (2^w.sum)
  rw [he] at hc
  exact (within_of_code_mod hw hz hc).mono hs

private theorem odd_lift (n x : ℕ) (hx : x%3 ≠ 0) :
    ∃ y : ℕ, y < 2*3^(n+1) ∧ y%2=1 ∧ y%3≠0 ∧ x ≡ y [MOD 3^(n+1)] := by
  let M := 3^(n+1)
  let r := x%M
  have hr : r < M := Nat.mod_lt x (by unfold M; positivity)
  have hu : r % 3 = x % 3 := Nat.mod_mod_of_dvd x
    (dvd_pow_self _ (Nat.succ_ne_zero n))
  have hm : M % 2 = 1 := by unfold M; rw [Nat.pow_mod]; norm_num
  have hd : M % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (Nat.succ_ne_zero n))
  by_cases h : r%2=1
  · refine ⟨r,by change r < 2*M; omega,h,by omega,?_⟩
    exact (show r = r%M from (Nat.mod_eq_of_lt hr).symm)
  · refine ⟨r+M,by change r+M < 2*M; omega,?_,?_,?_⟩
    · rw [Nat.add_mod]
      omega
    · rw [Nat.add_mod]
      omega
    · change r = (r+M)%M
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt hr]

/-- One odd representative per admissible residue class suffices. -/
theorem worst_table_iff (n s : ℕ) :
    worst n ≤ s ↔
      ∀ x < 2*3^(n+1), x%2=1 → x%3≠0 → TablePath n s x := by
  constructor
  · intro hs x _ _ hx
    exact (tablePath_iff _ _ _).mpr ((covers_worst n x hx).mono hs)
  · intro ht
    apply worst_le
    intro x hx
    obtain ⟨y,hy,ho,hu,hc⟩ := odd_lift n x hx
    exact table_transfer hc ((tablePath_iff _ _ _).mp (ht y hy ho hu))

/-- An integer strict comparison decides whether any finite depth
achieves a prescribed cost per inverse step from all odd roots. -/
theorem finite_cut {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    (∃ n : ℕ, 0 < n ∧
      ∀ x < 2*3^(n+1), x%2=1 → x%3≠0 → TablePath n (a*n/b) x) ↔
      3^b*b^b*(a-b)^(a-b) < a^a := by
  simpa only [← worst_table_iff, Nat.le_div_iff_mul_le hb, threshold] using
    rational_cut hb hba

/-- The threshold is attained by a positive odd integer root at each finite depth. -/
theorem finite_worst {n : ℕ} (hn : 0 < n) :
    ∃ x : ℕ, x < 2*3^(n+1) ∧ x%2=1 ∧ x%3≠0 ∧ minCost n x = worst n := by
  have ht : ¬ worst n ≤ worst n-1 := by have := worst_gt_length hn; omega
  rw [worst_table_iff] at ht
  push Not at ht
  obtain ⟨x,hx,ho,hu,hc⟩ := ht
  refine ⟨x,hx,ho,hu,le_antisymm (minCost_le_of_within (covers_worst _ _ hu)) ?_⟩
  by_contra! h
  exact hc ((tablePath_iff _ _ _).mpr ((within_minCost n x hu).mono (by omega)))

/-- A single statement including the finite definition of each minimum. -/
theorem uniform_threshold :
    ∃ x : ℝ, 8/5 < x ∧ x < 2 ∧ entropy x = Real.log 3 ∧
      Real.log 3 < x * Real.log 2 ∧
      ∃ m : ℕ → ℕ, (∀ n s, m n ≤ s ↔
          ∀ v < 2*3^(n+1), v%2=1 → v%3≠0 → TablePath n s v) ∧
        (∀ n : ℕ, 0 < n → x < (m n : ℝ)/n) ∧
        Tendsto (fun n : ℕ => (m n : ℝ)/n) atTop (𝓝 x) := by
  obtain ⟨x,hx,l,h,g,f,t⟩ := worst_endpoint
  exact ⟨x,hx,l,h,g,worst,worst_table_iff,f,t⟩

/-- The cuts use integers only. Decimal enclosure 1.6417941206 < κ < 1.6417941209. -/
theorem root_bounds {x : ℝ} (hx : 1 < x) (he : entropy x = Real.log 3) :
    111532/67933 < x ∧ x < 151357/92190 := by
  have lo := (entropy_lt_iff (a := 111532) (b := 67933) (by decide) (by decide)).mpr
    (by decide +kernel)
  have hi := (lt_entropy_iff (a := 151357) (b := 92190) (by decide) (by decide)).mpr
    (by decide +kernel)
  push_cast at lo hi
  constructor
  · by_contra! h
    exact lo.not_ge (he.symm.trans_le
      (entropy_strictMono.monotoneOn (Set.mem_Ioi.mpr hx)
        (Set.mem_Ioi.mpr (by norm_num : (1:ℝ) < 111532/67933)) h))
  · by_contra! h
    exact hi.not_ge ((entropy_strictMono.monotoneOn
      (Set.mem_Ioi.mpr (by norm_num : (1:ℝ) < 151357/92190))
        (Set.mem_Ioi.mpr hx) h).trans_eq he)

end Collatz.Carry
