import Collatz.PairCount
import Collatz.Safe

/-!
# Uniform sparsity of boundaries on the integer line

A set has zero upper Banach density when every sufficiently long
interval has small relative intersection with it, uniformly in the
location of the interval. A single length with a strong enough bound
suffices for each tolerance.
-/
namespace Collatz

def UniformlySparse (P : Nat → Prop) : Prop :=
  ∀ d : Nat, ∃ N : Nat, ∀ a n, N≤n → d*tally P a n < n

theorem UniformlySparse.sparse {P : Nat → Prop} (h : UniformlySparse P) : ¬ UpperDensity P := by
  rintro ⟨d,_,hd⟩
  obtain ⟨N,hN⟩ := h d
  obtain ⟨n,hn,he⟩ := hd N
  exact Nat.not_lt_of_ge he (hN 0 n hn)

theorem UniformlySparse.subset {P Q : Nat → Prop} (h : UniformlySparse Q)
    (i : ∀ x, P x → Q x) : UniformlySparse P := by
  intro d
  obtain ⟨N,hN⟩ := h d
  exact ⟨N,fun a n hn => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (tally_subset i a n)) (hN a n hn)⟩

theorem tally_either {P Q R : Nat → Prop} (h : ∀ x, P x → Q x ∨ R x) (a n : Nat) :
    tally P a n ≤ tally Q a n + tally R a n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_add P a n 1,tally_add Q a n 1,tally_add R a n 1,tally_one,tally_one,tally_one]
    have := h (a+n)
    split <;> split <;> split <;> first | omega | grind

theorem UniformlySparse.union {P Q : Nat → Prop} (hp : UniformlySparse P)
    (hq : UniformlySparse Q) : UniformlySparse (fun x => P x ∨ Q x) := by
  intro d
  obtain ⟨N,hN⟩ := hp (2*d)
  obtain ⟨M,hM⟩ := hq (2*d)
  refine ⟨N+M,fun a n hn => ?_⟩
  have h := hN a n (by omega)
  have g := hM a n (by omega)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (tally_either (fun _ e => e) a n))
  rw [Nat.mul_assoc] at h g
  rw [Nat.mul_add]
  omega

theorem tally_shift (P : Nat → Prop) (a n k : Nat) :
    tally (fun i => P (i+k)) a n = tally P (a+k) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_add _ a n 1,tally_add P _ n 1,ih,tally_one,tally_one,Nat.add_right_comm a n k]

theorem UniformlySparse.shift {P : Nat → Prop} (hp : UniformlySparse P) (k : Nat) :
    UniformlySparse (fun i => P (i+k)) := by
  intro d
  obtain ⟨N,hN⟩ := hp d
  exact ⟨N,fun a n hn => by rw [tally_shift]; exact hN _ _ hn⟩

theorem sparse_zero : UniformlySparse (fun x => x=0) := by
  intro d
  refine ⟨d+1,fun a n hn => ?_⟩
  obtain ⟨xs,hx,he,h⟩ := tally_list (fun x => x=0) a n
  have h₁ : xs ⊆ [0] := fun _ hg => List.mem_singleton.mpr (h _ hg).2.2
  rw [← he]
  have := Nat.mul_le_mul_left d (show xs.length≤1 from hx.length_le_of_subset h₁)
  omega

private theorem extend_tiles {P : Nat → Prop} {D L : Nat} (h : ∀ a, D*tally P a L ≤ L)
    (a k : Nat) : D*tally P a (k*L) ≤ k*L := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [Nat.succ_mul,tally_add,Nat.mul_add]
    exact Nat.add_le_add ih (h _)

theorem tile_window {P : Nat → Prop} {d L : Nat} (hL : 0<L)
    (h : ∀ a, 3*d*tally P a L ≤ L) (a n : Nat) (hn : L≤n) : d*tally P a n < n := by
  have g := extend_tiles h a (n/L+1)
  have hx : n ≤ (n/L+1)*L ∧ (n/L+1)*L ≤ 2*n := by
    rw [Nat.succ_mul,Nat.mul_comm (n/L)]
    have := Nat.mod_add_div n L
    have := Nat.mod_lt n hL
    omega
  have q := Nat.le_trans (Nat.mul_le_mul_left _ (tally_mono P a hx.1)) (Nat.le_trans g hx.2)
  rw [Nat.mul_assoc] at q
  omega

/-- A constant ordinary deadline gives any desired success rate for
one fixed offset in every sufficiently long interval. -/
theorem pair_deadline (d D : Nat) : ∃ B N, ∀ a n, N≤n → D*tally (Separate B d) a n < n := by
  obtain ⟨C,hC⟩ := pair_square
  let H := 3*D*(C+d.sqrt)+1
  have hp : 0<H := by unfold H; omega
  refine ⟨2*(H*H),2^(H*H),tile_window (Nat.two_pow_pos _) ?_⟩
  intro a
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = 3*D*(H*tally (Separate (2*(H*H)) d) a (2^(H*H))) := by ac_rfl
    _ ≤ 3*D*(2^(H*H)*(C+d.sqrt)) := Nat.mul_le_mul_left _ (hC H hp d a)
    _ = 3*D*(C+d.sqrt)*2^(H*H) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold H; omega)

theorem same_component_of_agreement {t x y : Nat} (hx : 0<x) (hy : 0<y)
    (he : steps t x=steps t y) : Linked x y :=
  ((Reaches.of_eq he).linked hx).trans ((steps_reach t y).linked hy).symm

theorem sparse_separation (d : Nat) : UniformlySparse (fun n => ¬ Linked n (n+d)) := by
  have h : UniformlySparse (fun n => 0<n ∧ ¬ Linked n (n+d)) := by
    intro D
    obtain ⟨B,N,hN⟩ := pair_deadline d D
    refine ⟨N,fun a n hn => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (hN a n hn)⟩
    exact tally_subset (fun x hx e =>
      hx.2 (same_component_of_agreement hx.1 (by omega : 0<x+d) e)) _ _
  exact (sparse_zero.union h).subset (fun x e => by
    rcases Nat.eq_zero_or_pos x with h|h
    · exact .inl h
    · exact .inr ⟨h,e⟩)

theorem sparse_switches {P : Nat → Prop} (hp : Invariant P) :
    UniformlySparse (Changes P) :=
  (sparse_separation 1).subset (fun _ hc he => hc (he.iff_of_invariant hp))

end Collatz
