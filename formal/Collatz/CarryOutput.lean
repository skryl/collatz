import Collatz.CarryMix

/-! # Lifting the destination collision score to independent windows -/

namespace Collatz.Carry
noncomputable section
open scoped Classical

variable {q L m r i k : ℕ} [NeZero q] {s t : Stage}

theorem Packet.output_le (p : Packet t.O) (μ : Law s.Ω)
    (hq : q = 3^L) (hm : r+i+(k+1) ≤ m)
    (g : t.O × ZMod (q^i) → ZMod (q^(k+1)) → ℝ)
    (hg : ∀ u (ν : Law (ZMod (q^(k+1)))), ν.expct (g u) ≤ sqMass ν.p) :
    μ.expct (fun x => p.eval q r (fun o z => g (o,lo q i z) (part q i (k+1) z)) (s.z x)) ≤
      (p.window q m (r+i) k s μ).output := by
  let P := s.obsLow q (r+i)
  let S := p.state q m (r+i)
  let X := Law.upper q (r+i) (k+1) s.z
  let Y := Law.upper q (r+i) (k+1) (p.norm q m)
  let f (x : s.Ω) (a : p.A) :=
    let z := p.num (s.z x) a / (q:ℤ)^r
    g (p.output (p.summary a),lo q i z) (part q i (k+1) z)
  change μ.expct (fun x => p.law.expct (f x)) ≤
    (μ.push P).expct fun u => (p.law.push S).expct fun v =>
      sqMass (conv (μ.posterior P X u).p (p.law.posterior S Y v).p)
  rw [μ.double_tower p.law P S f]
  apply Law.mono_pos
  intro u hu
  apply Law.mono_pos
  intro v hv
  obtain ⟨x,hx,_⟩ := μ.push_support P hu
  obtain ⟨a,ha,_⟩ := p.law.push_support S hv
  let d := p.power (p.summary a)
  let c := p.shift (p.summary a)
  let b := (↑(2^d:ℕ):ℤ)*(s.z x % (q:ℤ)^(r+i) + p.norm q m a % (q:ℤ)^(r+i))+c
  let o := (p.output (p.summary a),part q r i b)
  refine Law.mix_affine_le hq _ _ X Y f (g o) (hg o) d (part q (r+i) (k+1) b) ?_
  intro y a' hy ha'
  have hP := (μ.post_of_pos P hu hy).1.trans hx.symm
  have hS := (p.law.post_of_pos S hv ha').1.trans ha.symm
  have hxy := lo_iff.mp (show lo q (r+i) (s.z y) = lo q (r+i) (s.z x) from
    congrArg Prod.snd hP)
  have hsa : p.summary a' = p.summary a := congrArg Prod.fst hS
  have haa := lo_iff.mp (show lo q (r+i) (p.norm q m a') = lo q (r+i) (p.norm q m a) from
    congrArg Prod.snd hS)
  have hn : p.num (s.z y) a' = (↑(2^d:ℕ):ℤ) * s.z y + p.noise a' + c := by
    simp only [Packet.num, hsa, d, c, Nat.cast_pow, Nat.cast_ofNat]
  have hf : lo q m (p.noise a') = lo q m ((↑(2^d:ℕ):ℤ) * p.norm q m a') := by
    unfold Packet.norm
    rw [hsa]
    exact noise_equiv hq _ _ _
  obtain ⟨hlo,hhi⟩ := affine_pair (q := q) (r := r) (i := i) (k := k+1)
    (2^d) (s.z y) c (lo_mono hf hm)
  simp only [hxy,haa] at hlo hhi
  dsimp only [f]
  rw [hsa,hn,hlo,hhi]
  rfl

theorem Link.output_le (l : Link q r s t) (hq : q = 3^L) (hm : r+i+(k+1) ≤ m) :
    t.E q i (k+1) ≤ (s.base q r).expct fun u => (l.window m i k u).output := by
  obtain ⟨g,he,hg⟩ := t.law.witness (t.obsLow q i) (Law.upper q i (k+1) t.z) _ square_support
  let f (o : t.O) (z : ℤ) := g (o,lo q i z) (part q i (k+1) z)
  rw [Stage.E, he]
  change t.law.expct (fun y => f (t.obs y) (t.z y)) ≤ _
  rw [l.split f r]
  apply Law.mono_pos
  intro u hu
  refine le_trans (Law.eq_pos _ ?_).le ((l.pkt u).output_le (s := s) (s.fiber q r u) hq hm g hg)
  intro y hy
  have hu' : s.obsLow q r y = u := (s.law.post_of_pos _ hu hy).1
  have hp : l.draw (s.obs y) (s.low q r y) = l.pkt u := by rw [← hu']; rfl
  rw [hp]

end
end Collatz.Carry
