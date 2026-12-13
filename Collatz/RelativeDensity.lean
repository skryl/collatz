import Collatz.Variation

/-!
# Uniform proportions across fixed relative intervals

If the boundary of an invariant coloring on the ordinary integer
line has zero upper density, positive lower density persists in
[aL,(a+1)L), with a denominator independent of a. The threshold for
L is allowed to depend on a.
-/
namespace Collatz

theorem scale_pair {a p : Nat} (ha : 0<a) (hp : 0<p) :
    ∃ i j, p ∣ i ∧ a*2^i ≤ (a+1)*6^j ∧ (2*a+1)*6^j ≤ 2*a*2^i := by
  obtain ⟨A,D,hA,hD,h₁,h₂⟩ := upper_grid_periodic (d := 2*a+1) (by omega) hp
  let u := 2^(A+D)
  let v := 6^D
  have hv : 0<v := Nat.pow_pos (by decide)
  have hu : u=2^A*2^D := Nat.pow_add _ _ _
  have vexp : v=3^D*2^D := (Nat.mul_pow 3 2 D)
  have h₃ : v<u := by
    rw [hu,vexp]
    exact Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos _)
  have h₄ : (2*a+1)*u ≤ (2*(a+1))*v := by
    rw [hu,vexp,← Nat.mul_assoc,← Nat.mul_assoc,show 2*(a+1)=2*a+1+1 by omega]
    exact Nat.mul_le_mul_right _ h₂
  let P := fun k => (a+1)*v^k < a*u^k
  have p₀ : ¬ P 0 := by simp [P]
  have p₁ : P ((a+1)*v) := Nat.lt_of_lt_of_le (ratio_power hv h₃ (a+1))
    (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨k,_,hl,hh⟩ := crossing p₀ p₁
  unfold P at hl hh
  rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at hh
  refine ⟨(A+D)*k,D*k,Nat.dvd_mul_right_of_dvd (Nat.dvd_add hA hD) k,?_⟩
  rw [Nat.pow_mul,Nat.pow_mul]
  refine ⟨Nat.le_of_not_gt hl,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<a+1) hv)
  change (2*a+1)*v^k*((a+1)*v) ≤ 2*a*u^k*((a+1)*v)
  calc
    _ = (2*a+1)*((a+1)*v^k*v) := by ac_rfl
    _ ≤ (2*a+1)*(a*u^k*u) := Nat.mul_le_mul_left _ (Nat.le_of_lt hh)
    _ = a*u^k*((2*a+1)*u) := by ac_rfl
    _ ≤ a*u^k*(2*(a+1)*v) := Nat.mul_le_mul_left _ h₄
    _ = _ := by ac_rfl

theorem sparse_dilate {P : Nat → Prop} (h : ¬ UpperDensity P) (C : Nat)
    {D : Nat} (hD : 0<D) : ∃ N, ∀ L, N≤L → C*tally P 0 (D*L)<L := by
  obtain ⟨N,hN⟩ := Classical.not_forall.mp (show ¬ ∀ N,
      ∃ X, N≤X ∧ X≤((C+1)*D)*tally P 0 X from
    fun e => h ⟨_,Nat.mul_pos (by omega) hD,e⟩)
  refine ⟨N,?_⟩
  intro L hL
  have he : ((C+1)*D)*tally P 0 (D*L) < D*L := Nat.lt_of_not_ge fun e =>
    hN ⟨D*L,Nat.le_trans hL (Nat.le_mul_of_pos_left _ hD),e⟩
  rw [Nat.mul_comm (C+1) D,Nat.mul_assoc] at he
  have := Nat.lt_of_mul_lt_mul_left he
  rw [Nat.succ_mul] at this
  omega

private theorem amplify {A B d a F G E L : Nat} (ha : 0<a) (hb : 0<B)
    (h : (2*a+1)*B ≤ 2*a*A) (hg : A*F ≤ B*(F+G)+E)
    (hf : a*L ≤ d*F) (he : 4*d*E ≤ L) : L ≤ 4*d*G := by
  have h₁ := Nat.le_trans (Nat.mul_le_mul_right F h)
    (show 2*a*A*F ≤ 2*a*(B*(F+G)+E) by rw [Nat.mul_assoc (2*a)]; exact Nat.mul_le_mul_left _ hg)
  have h₂ : B*F ≤ 2*a*(B*G+E) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_add B,Nat.add_assoc,
      Nat.mul_add (2*a) (B*F),Nat.mul_assoc (2*a) B] at h₁
    omega
  have h₃ : B*L ≤ 2*d*(B*G+E) := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = B*(a*L) := by ac_rfl
      _ ≤ B*(d*F) := Nat.mul_le_mul_left _ hf
      _ = d*(B*F) := by ac_rfl
      _ ≤ d*(2*a*(B*G+E)) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ac_rfl
  have h₄ := Nat.le_trans he (Nat.le_mul_of_pos_left L hb)
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc 2 d E,Nat.mul_left_comm d B G] at h₃
  rw [Nat.mul_assoc] at h₄
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Nat.mul_assoc,Nat.mul_left_comm B 4]
  omega

/-- For each fixed positive a the interval [aL,(a+1)L) has a
uniform positive fraction of S. The same fraction works for all a. -/
theorem uniform_intervals_with {S V : Nat → Prop} {p : Nat} (hp : 0<p)
    (h₂ : ∀ i, p ∣ i → ∃ C, ∀ n, 2^i*tally S 0 n ≤ tally S 0 (2^i*n)+C*tally V 0 (2^i*n))
    (h₆ : ∀ j, ∃ C, ∀ n, tally S 0 (6^j*n) ≤ 6^j*tally S 0 n+C*tally V 0 (6^j*n))
    (hc : ¬ UpperDensity V) (hd : LowerDensity S) :
    ∃ d, 0<d ∧ ∀ a, 0<a → ∃ N, ∀ L, N≤L → L ≤ d*tally S (a*L) L := by
  obtain ⟨d,M,hpos,hf⟩ := hd
  refine ⟨4*d,by omega,?_⟩
  intro a ha
  obtain ⟨i,j,hp',hl,hu⟩ := scale_pair ha hp
  obtain ⟨C,hC⟩ := h₂ i hp'
  obtain ⟨E,hE⟩ := h₆ j
  have hb : 0<6^j := Nat.pow_pos (by decide)
  obtain ⟨N,hN⟩ := sparse_dilate hc (4*d*(C+E)) (Nat.mul_pos hb (by omega : 0<a+1))
  refine ⟨N+M,?_⟩
  intro L hL
  have le : 2^i*(a*L) ≤ 6^j*((a+1)*L) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ a,Nat.mul_comm _ (a+1)]
    exact Nat.mul_le_mul_right _ hl
  have he : 4*d*((C+E)*tally V 0 (6^j*((a+1)*L))) ≤ L := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc (6^j)]
    exact Nat.le_of_lt (hN L (by omega))
  have h₁ := hC (a*L)
  have h₂ := hE ((a+1)*L)
  have h₃ := tally_mono S 0 le
  have h₄ := Nat.mul_le_mul_left C (tally_mono V 0 le)
  have hx := hf (a*L) (Nat.le_trans (by omega : M≤L) (Nat.le_mul_of_pos_left _ ha))
  apply amplify ha hb hu _ hx he
  have hy : tally S 0 ((a+1)*L)=tally S 0 (a*L)+tally S (a*L) L := by
    rw [Nat.succ_mul,tally_add,Nat.zero_add]
  rw [← hy,Nat.add_mul C E]
  omega

theorem uniform_intervals {S : Nat → Prop} (hs : Invariant S)
    (hc : ¬ UpperDensity (Changes S)) (hd : LowerDensity S) :
    ∃ d, 0<d ∧ ∀ a, 0<a → ∃ N, ∀ L, N≤L → L ≤ d*tally S (a*L) L :=
  uniform_intervals_with (by decide : 0<1) (fun i _ => lower_twos hs i)
    (upper_sixes hs) hc hd

end Collatz
