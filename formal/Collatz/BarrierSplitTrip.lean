import Collatz.BarrierSplitPair
import Collatz.BarrierTrip

/-!
# Three weighted blocks and two complementary collision estimates
-/

namespace Collatz.Barrier.Strong.Split

open Finset

noncomputable def tripleMass (a : ℝ) (P L J k r f s s₃ t e B₁ B₂ u v j : ℕ) : ℝ :=
  ∑ x ∈ slab L f B₁, ∑ y ∈ splitSlab J t B₂ u v, ∑ z ∈ ending P e,
    if high P (k+P) f L x + high P r s J y + high P P s₃ P z = j then
      a^oddInputs L x * a^oddInputs J y * a^oddInputs P z else 0

/-- Combine the two balanced energies with the second moment of the last block. -/
theorem triple_bound {a C : ℝ} (ha : a = 1709000051/1000000000)
    (hC : 0 < C) (hM : TritEnergy a C)
    (P L J k r f s s₃ t e B₁ B₂ u v D j : ℕ)
    (hp : 12 ≤ P) (hk : P ≤ k)
    (h₁ : 2^P ≤ 3^f * 2^D) (hb₁ : B₁ ≤ P*3^f*2^D)
    (hs : NoSmall P r s) (hl : 2^P ≤ 2^u*3^v)
    (hb₂ : B₂ ≤ P*2^u*3^v) (hu : u ≤ J) :
    (tripleMass a P L J k r f s s₃ t e B₁ B₂ u v j)^4 ≤
      (40000*P*C)^2 * 2^D * (1001/1000:ℝ)^u * (101865/100000:ℝ)^(f+v) *
        (1+a)^(4*(L+J)+2*P) * (a^e)^2 / 2^(2*P) := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have hpair := TritEnergy.pair hM (L := L) (J := J) ha hC (t := t) hp hk h₁ hb₁ hs hl hb₂ hu
  have hend := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
    (ending_square P e a ha₀) 2
  unfold tripleMass
  apply (triple (slab L f B₁) (splitSlab J t B₂ u v) (ending P e)
    (high P (k+P) f L) (high P r s J) (high P P s₃ P)
    (fun x => a^oddInputs L x) (fun y => a^oddInputs J y) (fun z => a^oddInputs P z)
    (fun _ => pow_nonneg ha₀ _) (fun _ => pow_nonneg ha₀ _) (fun _ => pow_nonneg ha₀ _)
    (high_ending_inj P s₃ e) j).trans
  apply (mul_le_mul hpair hend (sq_nonneg _) (by positivity)).trans_eq
  rw [show 4*(L+J)+2*P = 4*(L+J) + P*2 by omega, pow_add (1+a), pow_mul (1+a) P 2]
  ring

end Collatz.Barrier.Strong.Split
