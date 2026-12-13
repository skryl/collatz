import Collatz.Slopes

/-! The converse to uniform synchronization gives a finite collision bound. -/

namespace Collatz

theorem map_distinct {xs : List Nat} {f : Nat → Nat} (hn : xs.Nodup)
    (hi : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i=j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht ?_⟩
    · intro h
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      have eq := hi y (List.mem_cons_of_mem _ hy) x (by simp) he
      exact hx (eq ▸ hy)
    · exact fun i h j h' => hi i (List.mem_cons_of_mem _ h) j (List.mem_cons_of_mem _ h')

/-- Agreement at any earlier common time persists at the deadline. -/
theorem steps_persist {x y i t : Nat} (hit : steps i x = steps i y) (hi : i ≤ t) :
    steps t x = steps t y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [steps_add, steps_add i d y, hit]

private theorem unique_in_class {x m y n t i j : Nat} (h : ¬ Compatible m n)
    (hi : steps t (x+m*i) = steps t (y+n*i)) (hj : steps t (x+m*j) = steps t (y+n*j))
    (he : i % 2^t = j % 2^t) : i=j := by
  suffices aux : ∀ s r : Nat, s < r → s%2^t = r%2^t →
      steps t (x+m*s) = steps t (y+n*s) →
      steps t (x+m*r) = steps t (y+n*r) → False by
    exact Classical.byContradiction fun hne =>
      (Nat.lt_or_gt_of_ne hne).elim (fun hl => aux i j hl he hi hj)
        (fun hl => aux j i hl he.symm hj hi)
  intro s r hlt heq hs hr
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
  have hpos : 0 < k := by
    by_cases hz : k=0
    · rw [hz,Nat.mul_zero] at hk
      omega
    · omega
  obtain ⟨u,_,hu⟩ := steps_six t (x+m*s)
  obtain ⟨v,_,hv⟩ := steps_six t (y+n*s)
  rw [show r=s+2^t*k by omega, show x+m*(s+2^t*k)=x+m*s+2^t*(m*k) by grind,
    show y+n*(s+2^t*k)=y+n*s+2^t*(n*k) by grind, hu, hv, hs] at hr
  apply h
  refine ⟨u,v,Nat.mul_right_cancel hpos ?_⟩
  rw [Nat.mul_assoc, Nat.mul_assoc (6^v)]
  exact Nat.add_left_cancel hr

/-- Away from the power-of-six slope ratios, at most 2^t indices
in the entire half-line can have synchronized by ordinary time t. -/
theorem incompatible_count {m n : Nat} (h : ¬ Compatible m n)
    (x y t : Nat) (xs : List Nat) (hn : xs.Nodup)
    (hits : ∀ k ∈ xs, ∃ i, i ≤ t ∧ steps i (x+m*k) = steps i (y+n*k)) :
    xs.length ≤ 2^t := by
  have hhit (k : Nat) (hk : k ∈ xs) :
      steps t (x+m*k) = steps t (y+n*k) := by
    obtain ⟨i,hi,he⟩ := hits k hk
    exact steps_persist he hi
  have hu := map_distinct (f := (· % 2^t)) hn (fun i hi j hj =>
    unique_in_class h (hhit i hi) (hhit j hj))
  have hsub : xs.map (· % 2^t) ⊆ List.range (2^t) := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  simpa using hu.length_le_of_subset hsub

end Collatz
