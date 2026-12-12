import Collatz.CarryPrice
import Collatz.CarrySupport

/-! # Conditional projection along an affine link -/

namespace Collatz.Carry
open Finset
noncomputable section

theorem Law.push_equiv {G : Type*} [Fintype G] [DecidableEq G] (μ : Law G) (φ : G ≃ G) :
    (μ.push φ).p = fun x => μ.p (φ.symm x) := by
  ext x
  simp only [Law.push, cell, ← Equiv.eq_symm_apply]
  simp

variable {q : ℕ} [NeZero q]

def AffineScore (q k : ℕ) [NeZero q] (Φ : (ZMod (q^k) → ℝ) → ℝ) : Prop :=
  ∀ (a : ℕ) (b : ZMod (q^k)) (μ : Law (ZMod (q^k))),
    Φ (μ.push (fun x => (↑(2^a:ℕ) : ZMod (q^k))*x+b)).p = Φ μ.p

theorem affine_score {L k : ℕ} (hq : q = 3^L)
    (Φ : (ZMod (q^k) → ℝ) → ℝ)
    (hφ : ∀ (a : ℕ) (b : ZMod (q^k)) (φ : Equiv.Perm (ZMod (q^k))),
      (∀ x, φ x = (↑(2^a:ℕ) : ZMod (q^k))*x+b) →
      ∀ p : ZMod (q^k) → ℝ, Φ (fun x => p (φ.symm x)) = Φ p) :
    AffineScore q k Φ := by
  intro a b μ
  let φ := (ZMod.unitOfCoprime (2^a) ((binary_coprime hq a).pow_right k)).mulLeft.trans
    (Equiv.addRight b)
  change Φ (μ.push φ).p = _
  rw [μ.push_equiv]
  exact hφ a b φ (fun _ => rfl) _

theorem value_affine_score {L : ℕ} (hq : q = 3^L) (k : ℕ) :
    AffineScore q k (value (digit q) k 0) :=
  affine_score hq _ (fun a b φ h p =>
    value_permuted k (2^a) (dvd_refl _) (binary_coprime hq a) b φ h p)

theorem square_affine_score {L : ℕ} (hq : q = 3^L) (k : ℕ) :
    AffineScore q k sqMass :=
  affine_score hq _ (fun _ _ φ _ p => φ.symm.sum_comp (fun x => p x ^ 2))

variable {s t : Stage} {r : ℕ}

def Packet.eval {O : Type} (q r : ℕ) (p : Packet O) (f : O → ℤ → ℝ) (x : ℤ) :=
  p.law.expct fun a => f (p.output (p.summary a)) (p.num x a / (q : ℤ)^r)

def Packet.atObs {O : Type} (p : Packet O) (f : O → ℤ → ℝ) (q r : ℕ) (x : ℤ) :=
  p.eval q r f x

theorem Link.split (l : Link q r s t) (f : t.O → ℤ → ℝ) (h : ℕ) :
    t.law.expct (fun y => f (t.obs y) (t.z y)) =
      (s.law.push (s.obsLow q h)).expct fun u =>
        (s.law.post (s.obsLow q h) u).expct fun x =>
          (l.draw (s.obs x) (s.low q r x)).eval q r f (s.z x) := by
  rw [Law.tower s.law (s.obsLow q h) (fun _ x =>
    (l.draw (s.obs x) (s.low q r x)).eval q r f (s.z x))]
  exact l.step f

omit [NeZero q] in
theorem Link.cell_draw (l : Link q r s t) {h : ℕ} (hr : r ≤ h)
    {x y : s.Ω} (he : s.obsLow q h y = s.obsLow q h x) :
    l.draw (s.obs y) (s.low q r y) = l.draw (s.obs x) (s.low q r x) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (s.obsLow_mono he hr)
  rw [h₁,h₂]

theorem Link.cost_shift (l : Link q r s t) (i k : ℕ)
    (Φ : (ZMod (q^k) → ℝ) → ℝ) (hS : Law.Supports Φ) (hA : AffineScore q k Φ) :
    t.law.cost (t.obsLow q i) (Law.upper q i k t.z) Φ ≤
    s.law.cost (s.obsLow q (r+i)) (Law.upper q (r+i) k s.z) Φ := by
  obtain ⟨g,he,hg⟩ := t.law.witness (t.obsLow q i) (Law.upper q i k t.z) _ hS
  let f (o : t.O) (z : ℤ) := g (o,lo q i z) (part q i k z)
  rw [he]
  change t.law.expct (fun y => f (t.obs y) (t.z y)) ≤ _
  rw [l.split f (r+i), Law.cost_eq]
  apply Law.mono_pos
  intro u hu
  obtain ⟨x,hx,_⟩ := s.law.push_support _ hu
  let p := l.draw (s.obs x) (s.low q r x)
  let μ := s.law.post (s.obsLow q (r+i)) u
  let X := Law.upper q (r+i) k s.z
  have hobs (y : s.Ω) (hy : 0 < μ.p y) :
      s.obsLow q (r+i) y = s.obsLow q (r+i) x :=
    (s.law.post_of_pos _ hu hy).1.trans hx.symm
  refine le_trans (μ.eq_pos (g := fun y => p.eval q r f (s.z y)) ?_).le ?_
  · intro y hy
    rw [l.cell_draw (Nat.le_add_right r i) (hobs y hy)]
  unfold Packet.eval
  rw [Law.expct_comm]
  refine le_trans (p.law.mono (g := fun _ => Φ (μ.push X).p) ?_) (p.law.const _).le
  intro a
  let m := p.power (p.summary a)
  let c := p.noise a + p.shift (p.summary a)
  let b := (↑(2^m:ℕ):ℤ) * (s.z x % (q:ℤ)^(r+i)) + c
  let o := (p.output (p.summary a), part q r i b)
  let Y (z : ZMod (q^k)) := (↑(2^m:ℕ) : ZMod (q^k)) * z + part q (r+i) k b
  have hu' := (hg o ((μ.push X).push Y)).trans_eq (hA m _ _)
  rw [Law.expct_push, Law.expct_push] at hu'
  refine le_trans (μ.eq_pos ?_).le hu'
  intro y hy
  have hxy := lo_iff.mp (show lo q (r+i) (s.z y) = lo q (r+i) (s.z x) from
    congrArg Prod.snd (hobs y hy))
  obtain ⟨hlo,hhi⟩ := affine_pair (q := q) (r := r) (i := i) (k := k)
    (F := 0) (y := 0) (2^m) (s.z y) c (by rw [mul_zero])
  have hn : p.num (s.z y) a = (↑(2^m:ℕ):ℤ) * s.z y + 0 + c := by
    simp only [Packet.num, m, c, Nat.cast_pow, Nat.cast_ofNat, add_zero, add_assoc]
  simp only [hxy, Int.zero_emod, add_zero, show part q (r+i) k 0 = 0 by simp [part]]
    at hlo hhi
  unfold f
  rw [hn, add_zero, hlo, hhi]
  rfl

end
end Collatz.Carry
