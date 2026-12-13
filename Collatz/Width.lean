import Collatz.Ballot

/-!
For the live channel each nonzero row is a coordinate vector. Its rank
over a field is therefore the number of distinct live endpoints. We count
these endpoints directly without needing linear algebra in the library.
-/
namespace Collatz
noncomputable section

def Reached (k y : Nat) : Prop := ∃ n < 2^k, Alive n k ∧ orbit n k = y

def width (k : Nat) := count (3^k) (Reached k)

def survivors (k : Nat) := count (2^k) (fun n => Alive n k)

theorem width_le (k : Nat) : width k ≤ survivors k :=
  count_image _ (fun n => orbit n k)

theorem decode_injective {u v k : Nat} (hu : u < 2^k) (hv : v < 2^k)
    (h : decode u k = decode v k) : u = v := by
  have e := congrArg (fun n => code n k) h
  simpa only [code_decode, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using e

theorem mod_separates {x y d : Nat} (l : x ≤ y+d) (r : y ≤ x+d)
    (e : x%(d+1) = y%(d+1)) : x = y := by
  have a := Nat.mod_add_div x (d+1)
  have b := Nat.mod_add_div y (d+1)
  rcases Nat.lt_trichotomy (x/(d+1)) (y/(d+1)) with h|h|h
  · have g := Nat.mul_le_mul_left (d+1) h
    rw [Nat.mul_succ] at g
    omega
  · rw [h] at a
    omega
  · have g := Nat.mul_le_mul_left (d+1) h
    rw [Nat.mul_succ] at g
    omega

def terminal (k w : Nat) := orbit (decode w k) k

theorem good_decode {k s w : Nat} (h : Good k s w) :
    Safe (decode w k) k ∧ odds (decode w k) k = s :=
  ⟨(safe_word_iff (code_decode w k)).mp h.1, (word_data (code_decode w k)).1.symm.trans h.2⟩

theorem fiber_cap (k s y : Nat) :
    count (2^k) (fun w => Good k s w ∧ terminal k w = y) ≤ s/3 + 1 := by
  rw [← count_all (s/3+1)]
  apply count_injection (fun w => decode w k % (s/3+1))
    (fun _ _ _ => ⟨Nat.mod_lt _ (by omega), True.intro⟩)
  intro u hu v hv gu gv he
  obtain ⟨a,ua⟩ := good_decode gu.1
  obtain ⟨b,vb⟩ := good_decode gv.1
  have t : orbit (decode u k) k = orbit (decode v k) k := gu.2.trans gv.2.symm
  have e := ua.trans vb.symm
  have h1 := fiber_span (fun j hj => a j (Nat.le_of_lt hj)) e t
  have h2 := fiber_span (fun j hj => b j (Nat.le_of_lt hj)) e.symm t.symm
  rw [ua] at h1
  rw [vb] at h2
  exact decode_injective hu hv (mod_separates h2 h1 he)

theorem layer_width (k s : Nat) : layer k s ≤ (s/3+1)*width k := by
  apply count_fibers (terminal k) _ (fun y _ => fiber_cap k s y)
  intro w _ h
  have hw := decode_lt w k
  have a := safe_alive (good_decode h).1
  exact ⟨Nat.lt_of_lt_of_le (carry_lt hw) (Nat.pow_le_pow_right (by decide) (odds_le _ _)),
    decode w k, hw, a, rfl⟩

/-- The finite ballot bound after all collisions have been taken into account. -/
theorem width_lower {k s : Nat} (hk : 0 < k) (h : 2^k ≤ 3^s) :
    binom k s ≤ k * ((s/3+1)*width k) :=
  Nat.le_trans (ballot_count hk h) (Nat.mul_le_mul_left k (layer_width k s))

/-- A finite tilted upper bound, allowing up to k small exceptional starts. -/
theorem survivors_upper {k s c : Nat} (h : 2*3^s < 2^k) (hc : 0 < c) :
    c^(s+1)*survivors k ≤ c^(s+1)*k + (1+c)^k := by
  let x (i : Nat) := i
  have hx : DistinctOn x (2^k) := fun _ _ _ _ e => e
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ (hits_le hx k)) (Nat.le_refl _))
  rw [← moment, survivors, count, hits, ← total_mul, ← total_mul, ← total_add]
  apply total_le
  intro i _
  by_cases ha : Alive i k
  · simp only [flag_yes ha, Nat.mul_one, x]
    by_cases e : i < k
    · rw [ite_eq_left e, Nat.mul_one]
      omega
    · have b := (alive_band ha (Nat.le_of_not_gt e)).2
      have hs : s < odds i k :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
      exact Nat.le_trans (Nat.pow_le_pow_right hc hs) (Nat.le_add_left _ _)
  · simp [ha, flag]

end
end Collatz
