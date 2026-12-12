import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation by a sliding middle block

Small nonzero differences of two multiples at consecutive cuts force
their ratios to agree. The endpoints of a long interval of such cuts
would give the same primitive pair, contradicting the obstruction.
-/

namespace Collatz.Barrier

/-- A small difference with a restricted ternary coefficient must vanish. -/
def NoSmall (P m s : ℕ) : Prop :=
  ∀ W V : ℤ, V.natAbs ≤ 4 * 2^(m-P) →
    ((2:ℤ)^m*W - 3^s*V).natAbs ≤ 2^(P-12) → (2:ℤ)^m*W = 3^s*V

private structure NearPair (P m s X Y : ℕ) : Prop where
  posX : 0 < X
  posY : 0 < Y
  divX : 2^m ∣ X
  divY : 3^s ∣ Y
  boundY : Y ≤ 3^s * (4 * 2^(m-P))
  close : Nat.dist X Y ≤ 2^(P-12)
  ne : X ≠ Y

private theorem pair_of_bad {P m s : ℕ} (hP : 12 ≤ P) (hm : P ≤ m)
    (hs : 2^P ≤ 3^s) (h : ¬NoSmall P m s) :
    ∃ X Y, NearPair P m s X Y := by
  unfold NoSmall at h
  push Not at h
  obtain ⟨W,V,hv,he,hn⟩ := h
  let X := (2:ℤ)^m*W
  let Y := (3:ℤ)^s*V
  have eqX : X.natAbs = 2^m * W.natAbs := by
    dsimp [X]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have eqY : Y.natAbs = 3^s * V.natAbs := by
    dsimp [Y]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have step : (2:ℕ)^(P-12) < 2^P :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have dx : 2^m ∣ X.natAbs := by rw [eqX]; exact Nat.dvd_mul_right _ _
  have dy : 3^s ∣ Y.natAbs := by rw [eqY]; exact Nat.dvd_mul_right _ _
  have xlow : X.natAbs = 0 ∨ 2^P ≤ X.natAbs := by
    rcases Nat.eq_zero_or_pos X.natAbs with hz|hp
    · exact Or.inl hz
    · exact Or.inr ((Nat.pow_le_pow_right (by decide) hm).trans (Nat.le_of_dvd hp dx))
  have ylow : Y.natAbs = 0 ∨ 2^P ≤ Y.natAbs := by
    rcases Nat.eq_zero_or_pos Y.natAbs with hz|hp
    · exact Or.inl hz
    · exact Or.inr (hs.trans (Nat.le_of_dvd hp dy))
  change (X-Y).natAbs ≤ _ at he
  change X ≠ Y at hn
  refine ⟨X.natAbs,Y.natAbs,?_,?_,dx,dy,?_,?_,?_⟩
  · omega
  · omega
  · rw [eqY]
    exact Nat.mul_le_mul_left _ hv
  · unfold Nat.dist
    omega
  · omega

private theorem adjacent {P m s X Y m' s' X' Y' : ℕ}
    (hP : 12 ≤ P) (hm : P ≤ m) (hm' : m' ≤ m) (hmm : m ≤ m'+1)
    (hs : s ≤ s') (hss : s' ≤ s+1)
    (h : NearPair P m s X Y) (h' : NearPair P m' s' X' Y') :
    X * Y' = X' * Y := by
  have hl : Y' ≤ 3^(s+1) * (4 * 2^(m-P)) := by
    apply h'.boundY.trans
    have hp : m'-P ≤ m-P := by omega
    gcongr
  have hc : 2^(P-12) * 16 * 2^(m-P) < 2^m' := by
    rw [show (16:ℕ) = 2^4 from rfl, ← pow_add, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hdist : Nat.dist (X*Y') (X'*Y) < 2^m' * 3^s := by
    calc
      _ ≤ Nat.dist (X*Y') (Y*Y') + Nat.dist (Y*Y') (X'*Y) :=
        Nat.dist.triangle_inequality _ _ _
      _ = Nat.dist X Y * Y' + Nat.dist X' Y' * Y := by
        rw [Nat.dist_mul_right, Nat.dist_comm (Y*Y'), mul_comm Y Y', Nat.dist_mul_right]
      _ ≤ 2^(P-12) * (3^(s+1) * (4 * 2^(m-P))) +
                2^(P-12) * (3^s * (4 * 2^(m-P))) := by
        exact Nat.add_le_add (Nat.mul_le_mul h.close hl) (Nat.mul_le_mul h'.close h.boundY)
      _ = 2^(P-12) * 16 * 2^(m-P) * 3^s := by rw [pow_succ]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hc (by positivity)
  have dx := Nat.mul_dvd_mul ((Nat.pow_dvd_pow 2 hm').trans h.divX)
    ((Nat.pow_dvd_pow 3 hs).trans h'.divY)
  have dy := Nat.mul_dvd_mul h'.divX h.divY
  by_contra hn
  exact hdist.not_ge (Nat.le_of_dvd (Nat.dist_pos_of_ne hn)
    (Nat.dvd_add (Nat.dvd_sub dx dy) (Nat.dvd_sub dy dx)))

private theorem factor {P B p b x D : ℕ} (pp : Nat.Prime p)
    (hx : 0 < x) (hd : 0 < D) (hD : D ≤ 2^P)
    (hv : p^b ∣ x*D) (hu : x*D ≤ p^b * 2^(B+10)) :
    ∃ a u : ℕ, x = p^a * u ∧ b ≤ P+a ∧ p^b ≤ p^a*2^P ∧ 0 < u ∧ u ≤ 2^(B+10) := by
  obtain ⟨W,hw⟩ := hv
  have hW : 0 < W := Nat.pos_of_ne_zero (fun he => by
    rw [he, mul_zero] at hw
    exact (Nat.mul_pos hx hd).ne' hw)
  have hxv : x ∣ p^b * W := ⟨D, hw.symm⟩
  obtain ⟨j,u,hj,huw,hex⟩ := Nat.dvd_mul.mp hxv
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow pp).mp hj
  have hup := Nat.le_of_dvd hW huw
  have hp : p^b ≤ p^a*2^P := by
    apply Nat.le_of_mul_le_mul_right _ hW
    calc
      p^b * W = x * D := hw.symm
      _ = p^a * u * D := by rw [hex]
      _ ≤ p^a * W * 2^P := Nat.mul_le_mul (Nat.mul_le_mul_left _ hup) hD
      _ = p^a * 2^P * W := by ring
  refine ⟨a,u,hex.symm,?_,hp,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_right pp.one_lt).mp
    rw [add_comm, pow_add]
    exact hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pp.two_le _))
  · exact Nat.pos_of_ne_zero (fun he => by
      rw [he,mul_zero] at hex
      exact hx.ne hex)
  · apply hup.trans
    rw [hw] at hu
    exact Nat.le_of_mul_le_mul_left hu (pow_pos pp.pos _)

/-- The digits of a nonzero reduced discrepancy cannot be spent a second
time on common factors of the two inputs. -/
private theorem primitive_scale {P x y D : ℕ} (hn : x ≠ y) (hd : 0 < D)
    (hc : Nat.dist (x*D) (y*D) ≤ 2^(P-12)) :
    (Nat.dist x y).log2 ≤ P-12 ∧ D ≤ 2^(P-(Nat.dist x y).log2) := by
  rw [Nat.dist_mul_right] at hc
  have hx := Nat.log2_self_le (Nat.dist_pos_of_ne hn).ne'
  have hb := (Nat.mul_le_mul_right D hx).trans hc
  have hle : (Nat.dist x y).log2 ≤ P-12 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.le_mul_of_pos_right _ hd).trans hb)
  refine ⟨hle, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(Nat.dist x y).log2)
  rw [← pow_add, Nat.add_sub_of_le (by omega : (Nat.dist x y).log2 ≤ P)]
  exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem first_bound {P B m s X Y : ℕ}
    (h : NearPair P m s X Y) (hm : P ≤ m) (hs : 3^s ≤ 2^(P+B)) :
    X ≤ 2^m * 2^(B+10) := by
  have hb : Y ≤ 4 * 2^(m+B) := by
    calc
      _ ≤ 2^(P+B) * (4 * 2^(m-P)) := h.boundY.trans (Nat.mul_le_mul_right _ hs)
      _ = 4 * (2^(P+B)*2^(m-P)) := by ring
      _ = _ := by rw [← pow_add, show P+B+(m-P) = m+B by omega]
  have hp : 2^(P-12) ≤ 2^(m+B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum := (Nat.dist_tri_left' X Y).trans (Nat.add_le_add h.close hb)
  rw [← pow_add, ← Nat.add_assoc, pow_add]
  rw [show (2:ℕ)^10 = 1024 from rfl]
  omega

private theorem endpoints {P B m s X Y m' s' X' Y' : ℕ}
    (h : NearPair P m s X Y) (h' : NearPair P m' s' X' Y')
    (hm : P ≤ m) (hm' : m' ≤ P+B)
    (hs : 3^s ≤ 2^(P+B))
    (heq : X * Y' = X' * Y) :
    ∃ d a c u v : ℕ, d ≤ P-12 ∧ m ≤ P-d+a ∧ s' ≤ P-d+c ∧
      3^s' ≤ 3^c*2^(P-d) ∧ 0 < u ∧ 0 < v ∧ u ≤ 2^(B+10) ∧ v ≤ 2^(B+10) ∧
      2^a*u ≠ 3^c*v ∧ Nat.dist (2^a*u) (3^c*v) ≤ 2^(d+1) := by
  obtain ⟨x,y,hxy,ex,ey⟩ := Nat.exists_coprime X Y
  let D := Nat.gcd X Y
  change X = x*D at ex
  change Y = y*D at ey
  have hx : 0 < x := by
    have hp := h.posX
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at ex
    omega
  have hd : 0 < D := by
    have hp := h.posX
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ex
    omega
  have hy : 0 < y := by
    have hp := h.posY
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at ey
    omega
  have hn : x ≠ y := by
    intro e
    apply h.ne
    rw [ex,ey,e]
  have cross : x * Y' = y * X' := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      x * Y' * D = x * D * Y' := by ring
      _ = X' * (y * D) := by rw [← ex, ← ey, heq]
      _ = _ := by ring
  have hdiv := hxy.dvd_of_dvd_mul_left (show x ∣ y * X' from ⟨Y',cross.symm⟩)
  obtain ⟨D',ex'⟩ := hdiv
  have ey' : Y' = y * D' := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [cross,ex']
    ring
  have hd' : 0 < D' := by
    have hp := h'.posX
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ex'
    omega
  have hdX := h.divX
  have hdY := h'.divY
  have hbX := first_bound h (by omega) hs
  have hbY : Y' ≤ 3^s' * 2^(B+10) := by
    apply h'.boundY.trans
    apply Nat.mul_le_mul_left
    rw [show (4:ℕ) = 2^2 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc := h.close
  have hc' := h'.close
  rw [ex,ey] at hc
  rw [ex',ey'] at hc'
  rw [ex] at hdX hbX
  rw [ey'] at hdY hbY
  obtain ⟨hl,hD⟩ := primitive_scale hn hd hc
  obtain ⟨a,u,ha,ha',_,hu,hU⟩ := factor Nat.prime_two hx hd hD hdX hbX
  obtain ⟨c,v,hc₀,hc₁,hc₂,hv,hV⟩ :=
    factor Nat.prime_three hy hd' (primitive_scale hn hd' hc').2 hdY hbY
  refine ⟨_,a,c,u,v,hl,ha',hc₁,hc₂,hu,hv,hU,hV,?_,?_⟩
  · rwa [← ha, ← hc₀]
  · rw [← ha, ← hc₀]
    exact ((Nat.log2_lt (Nat.dist_pos_of_ne hn).ne').mp (Nat.lt_succ_self _)).le

private theorem slide_failure {P B k U : ℕ}
    (s : ℕ → ℕ) (hP : 12 ≤ P) (hb : P ≤ B)
    (hu : U ≤ P) (hu' : U+U ≤ k)
    (hlo : 2^P ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(P+B))
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1)
    (h : ¬ ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall P (k+P-b) (s b)) :
    ∃ d a c u v : ℕ, d ≤ P-12 ∧ k+P-U ≤ P-d+a ∧ (s (k-U)) ≤ P-d+c ∧
      3^(s (k-U)) ≤ 3^c*2^(P-d) ∧ 0 < u ∧ 0 < v ∧ u ≤ 2^(B+10) ∧ v ≤ 2^(B+10) ∧
      2^a*u ≠ 3^c*v ∧ Nat.dist (2^a*u) (3^c*v) ≤ 2^(d+1) := by
  push Not at h
  have hmon : Monotone s := monotone_nat_of_le_succ (fun b => (hs b).1)
  have bad (b : ℕ) (hb : U ≤ b) (hc : b+U ≤ k) :
      ∃ X Y, NearPair P (k+P-b) (s b) X Y :=
    pair_of_bad (by omega) (by omega)
      (hlo.trans (Nat.pow_le_pow_right (by decide) (hmon hb))) (h b hb hc)
  obtain ⟨X,Y,h₀⟩ := bad U le_rfl (by omega)
  have chain (b : ℕ) (hb : U ≤ b) (hc : b+U ≤ k) :
      ∃ X' Y', NearPair P (k+P-b) (s b) X' Y' ∧ X * Y' = X' * Y := by
    induction b, hb using Nat.le_induction with
    | base => exact ⟨X,Y,h₀,rfl⟩
    | succ b hb ih =>
      obtain ⟨u,v,huv,heq⟩ := ih (by omega)
      obtain ⟨w,z,hwz⟩ := bad (b+1) (by omega) hc
      have he := adjacent (by omega) (by omega) (by omega) (by omega)
        (hs b).1 (hs b).2 huv hwz
      refine ⟨w,z,hwz,?_⟩
      apply Nat.eq_of_mul_eq_mul_right huv.posY
      calc
        X*z*v = X*v*z := by ring
        _ = u*Y*z := by rw [heq]
        _ = u*z*Y := by ring
        _ = w*v*Y := by rw [he]
        _ = w*Y*v := by ring
  obtain ⟨X',Y',h₁,he⟩ := chain (k-U) (by omega) (by omega)
  exact endpoints h₀ h₁ (by omega) (by omega) hhi he

/-- The sliding argument with a separate bound `B` on the binary size
of the cofactors. The obstruction thresholds `A` and `C` depend only on
the binary order at the first cut and the ternary order at the last. -/
theorem slide_general {P B A C k U : ℕ}
    (hobs : ∀ {a c u v : ℕ}, A ≤ a → C ≤ c →
      0 < u → 0 < v → u ≤ 2^(B+10) → v ≤ 2^(B+10) → (2:ℕ)^a*u ≠ 3^c*v →
      2^(B+10) < Nat.dist (2^a*u) (3^c*v))
    (s : ℕ → ℕ) (hP : 12 ≤ P) (hb : P ≤ B) (hk : A+U ≤ k)
    (hu : U ≤ P) (hu' : U+U ≤ k)
    (hlo : 2^P ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(P+B)) (hend : P+C ≤ s (k-U))
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall P (k+P-b) (s b) := by
  by_contra h
  obtain ⟨d,a,c,u,v,hd,ha,hc,_,hU,hV,hx,hy,hn,hz⟩ :=
    slide_failure s hP hb hu hu' hlo hhi hs h
  exact (hobs (by omega : A ≤ a) (by omega : C ≤ c) hU hV hx hy hn).not_ge
    (hz.trans (Nat.pow_le_pow_right (by decide) (by omega)))

set_option exponentiation.threshold 512 in
/-- Sliding with the discrepancy cost retained. At the last cut we convert
trits to bits before charging the common factor. -/
theorem slide_charged {P B k U K G : ℕ}
    (hobs : ∀ {d a c u v : ℕ}, d ≤ P-12 → K ≤ a+(P-d) →
      200*K ≤ 317*c+200*(P-d+G) → 0 < u → 0 < v →
      u ≤ 2^(B+10) → v ≤ 2^(B+10) → (2:ℕ)^a*u ≠ 3^c*v →
      2^(d+1) < Nat.dist (2^a*u) (3^c*v))
    (s : ℕ → ℕ) (hP : 12 ≤ P) (hb : P ≤ B) (hk : K ≤ k+P-U)
    (hu : U ≤ P) (hu' : U+U ≤ k)
    (hlo : 2^P ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(P+B))
    (hend : 2^K ≤ 3^(s (k-U))*2^G)
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall P (k+P-b) (s b) := by
  by_contra h
  obtain ⟨d,a,c,u,v,hd,ha,_,hc,hU,hV,hx,hy,hn,hz⟩ :=
    slide_failure s hP hb hu hu' hlo hhi hs h
  have hle := hend.trans (Nat.mul_le_mul_right _ hc)
  rw [mul_assoc, ← pow_add] at hle
  have ht : 200*K ≤ 317*c+200*(P-d+G) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm 200 K, pow_mul, pow_add _ (317*c), mul_comm 200, pow_mul _ (P-d+G)]
    apply (Nat.pow_le_pow_left hle 200).trans
    rw [mul_pow, ← pow_mul, mul_comm c, pow_mul, pow_mul _ 317]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^200 ≤ 2^317) c)
  exact (hobs hd (by omega : K ≤ a+(P-d)) ht hU hV hx hy hn).not_ge hz

/-- Some admissible cut has no small nonzero difference, provided the
large powers in the primitive endpoint pair satisfy the stated obstruction. -/
theorem slide (hobs : ∀ {P a c u v : ℕ}, 10000 ≤ P → 17*P ≤ a → 11*P ≤ c →
    0 < u → 0 < v → u ≤ 2^(P+10) → v ≤ 2^(P+10) → (2:ℕ)^a*u ≠ 3^c*v →
    2^(P+10) < Nat.dist (2^a*u) (3^c*v))
    {P k U : ℕ} (s : ℕ → ℕ) (hP : 10000 ≤ P) (hk : 20*P ≤ k) (hu : U ≤ P)
    (hlo : 2^P ≤ 3^(s U)) (hhi : 3^(s U) ≤ 2^(2*P)) (hend : 12*P ≤ s (k-U))
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, U ≤ b ∧ b+U ≤ k ∧ NoSmall P (k+P-b) (s b) := by
  exact slide_general (B := P) (A := 17*P) (C := 11*P)
    (hobs hP) s (by omega) le_rfl (by omega) hu (by omega) hlo
    (by rwa [← two_mul]) (by rwa [show P+11*P = 12*P by omega]) hs

end Collatz.Barrier
