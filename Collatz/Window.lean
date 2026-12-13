import Collatz.Shift
import Collatz.Width

/-!
Transfer counts from a chosen interval before the shift to an arbitrary
interval afterwards. All shifts here are at the same time with the same odd
count. Only a polynomial factor is lost in passing from safe starts to rank.
-/
namespace Collatz
noncomputable section

def inputBase (b i h : Nat) := 2^i * (b/3^h+1)

theorem cut_upper {n i : Nat} (low : 3^(odds n i) ≤ 2^i) :
    orbit n i < n + 3^(odds n i) := by
  obtain ⟨_,ho,he⟩ := split_boundary n i
  have a := carry_lt (Nat.mod_lt n (Nat.two_pow_pos i))
  rw [← ho] at a
  have f := Nat.mul_le_mul_right (n/2^i) low
  have z := Nat.mod_add_div n (2^i)
  omega

theorem window_transfer {b i h W u : Nat} (small : 3^h ≤ 2^i) (wide : 3^h ≤ W)
    (hu : u < W) (hh : odds (inputBase b i h+u) i = h) :
    b ≤ orbit (inputBase b i h+u) i ∧ orbit (inputBase b i h+u) i < b+4*W := by
  obtain ⟨_,ho,he⟩ := lift u i (b/3^h+1)
  rw [inputBase, Nat.add_comm, ho] at hh
  have r := cut_upper (n := u) (i := i) (by rwa [hh])
  rw [hh] at r
  have m := Nat.mod_add_div b (3^h)
  have f := Nat.mod_lt b (by exact Nat.pow_pos (by decide : 0 < 3) : 0 < 3^h)
  rw [inputBase, Nat.add_comm, he, hh, Nat.mul_succ]
  omega

theorem cut_injective {n m i : Nat}
    (hc : code n i = code m i) (he : orbit n i = orbit m i) : n = m := by
  have hm : code m i = code m i % 2^i := (Nat.mod_eq_of_lt (code_lt _ _)).symm
  have eq := word_value (hc.trans hm)
  rw [he, ← word_value hm, numeratorAt, numeratorAt] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_right_cancel eq)

def safeCount (b W H : Nat) := count W (fun u => Safe (b+u) H)

/-- Any family P of usable offsets in the selected input window. -/
theorem shift_count {P : Nat → Prop} {b i h W H : Nat}
    (small : 3^h ≤ 2^i) (wide : 3^h ≤ W)
    (good : ∀ u < W, P u →
      odds (inputBase b i h+u) i = h ∧ Safe (orbit (inputBase b i h+u) i) H) :
    count W P ≤ 2^i * safeCount b (4*W) H := by
  let x (u : Nat) := inputBase b i h+u
  let f (u : Nat) := orbit (x u) i - b
  have lands : ∀ u < W, P u → f u < 4*W ∧ Safe (b+f u) H := by
    intro u hu up
    obtain ⟨a,s⟩ := good u hu up
    obtain ⟨l,r⟩ := window_transfer small wide hu a
    dsimp only [f, x]
    rw [Nat.add_sub_of_le l]
    exact ⟨by omega, s⟩
  apply count_fibers f lands
  intro y _
  rw [← count_all (2^i)]
  apply count_injection (fun u => code (x u) i)
    (fun _ _ _ => ⟨code_lt _ _, True.intro⟩)
  intro u hu v hv pu pv hc
  have a := (window_transfer small wide hu (good _ hu pu.1).1).1
  have z := (window_transfer small wide hv (good _ hv pv.1).1).1
  have fg := pu.2.trans pv.2.symm
  dsimp only [f, x] at fg hc
  exact Nat.add_left_cancel (cut_injective hc (by omega))

def outputLimit (b W H : Nat) := 3^H*(b+W+1)

theorem output_lt {b W u : Nat} (hu : u < W) (H : Nat) :
    orbit (b+u) H < outputLimit b W H := by
  obtain ⟨_,ho,he⟩ := split_boundary (b+u) H
  have s := carry_lt (Nat.mod_lt (b+u) (Nat.two_pow_pos H))
  rw [← ho] at s
  have f := Nat.pow_le_pow_right (by decide : 0 < 3) (odds_le (b+u) H)
  have q := Nat.div_le_self (b+u) (2^H)
  have z := Nat.mul_le_mul f (show (b+u)/2^H ≤ b+W by omega)
  rw [outputLimit, Nat.mul_succ]
  omega

def rangeRank (b W H : Nat) :=
  count (outputLimit b W H) fun y => ∃ u < W, Alive (b+u) H ∧ orbit (b+u) H = y

theorem range_rank_lower (b W H : Nat) :
    safeCount b W H ≤ ((H+1)*(H/3+1))*rangeRank b W H := by
  apply count_fibers (fun u => orbit (b+u) H)
    (fun u hu a => ⟨output_lt hu H, u, hu, safe_alive a, rfl⟩)
  intro y _
  let family (s u : Nat) := Safe (b+u) H ∧ orbit (b+u) H = y ∧ odds (b+u) H = s
  apply Nat.le_trans (count_cover (M := H+1) family
    (fun u _ p => ⟨_, Nat.lt_succ_of_le (odds_le (b+u) H), p.1, p.2, rfl⟩))
  rw [Nat.mul_comm, ← total_const]
  apply total_le
  intro s hs
  rw [← count_all (H/3+1)]
  apply count_injection (fun u => (b+u)%(H/3+1))
    (fun _ _ _ => ⟨Nat.mod_lt _ (by omega), True.intro⟩)
  intro u _ v _ p q e
  have c := p.2.2.trans q.2.2.symm
  have a := p.2.1.trans q.2.1.symm
  have l := fiber_span (fun _ g => p.1 _ (Nat.le_of_lt g)) c a
  have r := fiber_span (fun _ g => q.1 _ (Nat.le_of_lt g)) c.symm a.symm
  rw [p.2.2] at l
  rw [q.2.2] at r
  exact Nat.add_left_cancel (mod_separates (by omega) (by omega) e)

end
end Collatz
