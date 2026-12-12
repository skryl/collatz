import Collatz.ForcedThreeBound
import Collatz.Counts

/-!
# A uniform positive fraction of depths with at most three extra bits
Use one table step for each failure of the three-bit test. Successful
steps only increase the scale, so the order of the steps is immaterial
for the final estimate.
-/

namespace Collatz.Carry.Forced.Three

open Finset
open scoped Classical

private theorem advance {u v n : ℕ} (hu : 3*u+32 ≤ 2*v)
    (h : 16*(pairEnvelope n).1 ≤ u*2^worst n) :
    16*(pairEnvelope (n+1)).1 ≤ v*2^worst (n+1) := by
  have ht := Nat.pow_le_pow_right (n := 2) (by decide) (cost_strict n)
  rw [pow_succ] at ht
  have ha := Nat.mul_le_mul_left u ht
  have hb := Nat.mul_le_mul_right (2^worst (n+1)) hu
  have hc := simple n
  rw [← mul_assoc, mul_comm _ 2] at ha
  rw [add_mul,mul_assoc,mul_assoc] at hb
  omega

private theorem initial (n : ℕ) (hn : 1 ≤ n) (h₅ : n ≤ 5) :
    (pairEnvelope n).1 < 16*2^worst n := by
  have h₁ := advance (n := 0) (u := 0) (v := 16) (by decide) (by simp [pairEnvelope])
  have h₂ := advance (v := 40) (by decide) h₁
  have h₃ := advance (v := 76) (by decide) h₂
  have h₄ := advance (v := 130) (by decide) h₃
  have h₅' := advance (v := 211) (by decide) h₄
  have hp : 0 < 2^worst n := by positivity
  norm_num at h₁ h₂ h₃ h₄ h₅'
  interval_cases n <;> omega

private theorem count_all {P : ℕ → Prop} {N : ℕ} (h : ∀ n : ℕ, 1 ≤ n → n ≤ N → P n) :
    count P N = N := by
  have he : anchors P N = Icc 1 N := by
    ext n
    rw [mem_anchors, mem_Icc]
    exact ⟨fun ⟨hl,hu,_⟩ => ⟨hl,hu⟩, fun ⟨hl,hu⟩ => ⟨hl,hu,h n hl hu⟩⟩
  simp [count,he]

private theorem count_update (P : ℕ → Prop) (N : ℕ) :
    count P (N+1) = count P N + if P (N+1) then 1 else 0 := by
  by_cases h : P (N+1)
  · have he : anchors P (N+1) = insert (N+1) (anchors P N) := by
      ext n
      rw [mem_anchors,mem_insert,mem_anchors]
      by_cases hn : n = N+1
      · simp [hn,h]
      · grind
    rw [ite_eq_left h, count, he, card_insert_of_notMem (by simp)]
    rfl
  · have he : anchors P (N+1) = anchors P N := by
      ext n
      rw [mem_anchors,mem_anchors]
      grind
    rw [ite_eq_right h, count, he]
    rfl

private theorem reset {n d : ℕ} (h : Scaled n d (row 131)) : Scaled n (d+215) (row 0) := by
  obtain ⟨ha,_,hk⟩ := restart
  obtain ⟨hc,hf,_,_⟩ := h
  have hx : (pairEnvelope n).1 ≤ 16*2^(d+215) := by
    rw [add_comm,pow_add,← mul_assoc]
    exact le_trans hf (Nat.mul_le_mul_right (2^d) ha)
  have hh : worst n ≤ 0+(d+215) := by omega
  exact ⟨hh,hx,le_trans (pairEnvelope_snd_le n) hx,fun _ => hx⟩


private theorem iterate {P : ℕ → Prop}
    (hp : ∀ n : ℕ, (pairEnvelope n).1 < 16*2^worst n → P n)
    (h5 : worst 5 ≤ 14) {N : ℕ} (hn : 5 ≤ N) :
    ∃ i d : ℕ, i < 131 ∧ Scaled N d (row i) ∧
      131*(d+1)+215*i ≤ 215*N+178*count P N := by
  induction N, hn using Nat.le_induction with
  | base =>
    have hcount : count P 5 = 5 := count_all fun n hl hu => hp n (initial n hl hu)
    have hx : (pairEnvelope 5).1 ≤ 16*2^14 :=
      (initial 5 (by decide) (by decide)).le.trans
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) h5))
    exact ⟨0,14,by decide,⟨h5,hx,(pairEnvelope_snd_le _).trans hx,fun _ => hx⟩,by omega⟩
  | succ n hn ih =>
    obtain ⟨i,d,hi,hs,hw⟩ := ih
    have hv := (checked_prefix i hi).1
    rw [count_update]
    by_cases hn' : P (n+1)
    · rw [ite_eq_left hn']
      exact ⟨i,d+3,hi,step_good (by omega) hs hv,by omega⟩
    · rw [ite_eq_right hn']
      have hb : 16*2^worst (n+1) ≤ (pairEnvelope (n+1)).1 :=
        le_of_not_gt (fun h => hn' (hp _ h))
      have ht : Scaled (n+1) d (row (i+1)) := step_bad hs hv hb
      by_cases he : i+1 = 131
      · rw [he] at ht
        exact ⟨0,d+215,by decide,reset ht,by omega⟩
      · exact ⟨i+1,d,by omega,ht,by omega⟩

/-- Counting the successful test depths bounds the worst-case cost. -/
theorem upper {P : ℕ → Prop}
    (hp : ∀ n : ℕ, (pairEnvelope n).1 < 16*2^worst n → P n)
    (h5 : worst 5 ≤ 14) {N : ℕ} (hn : 1 ≤ N) :
    131*worst N ≤ 215*N + 178*count P N ∨ count P N = N := by
  by_cases h : 5 ≤ N
  · obtain ⟨i,d,hi,hs,he⟩ := iterate hp h5 h
    have hi' := (checked_prefix i hi).2
    obtain ⟨hc,_,_,_⟩ := hs
    exact Or.inl (by omega)
  · exact Or.inr (count_all fun n hl hu => hp n (initial n hl (by omega)))

end Collatz.Carry.Forced.Three

namespace Collatz.Carry.Forced

/-- More than one depth in 2,373 has inverse-error cost at most three
bits above the minimum universal time. -/
theorem three_density
    (hbits : ∀ n : ℕ, (pairEnvelope n).1 < 16*2^worst n → bitsNeeded n ≤ worst n+3)
    (h5 : worst 5 ≤ 14)
    (hl : ∀ N : ℕ, 1 ≤ N → 1641794*N < 1000000*worst N)
    (N : ℕ) (hn : 1 ≤ N) :
    N < 2373 * count (fun n => bitsNeeded n ≤ worst n+3) N := by
  have hh := hl N hn
  rcases Three.upper (P := fun n => bitsNeeded n ≤ worst n+3) hbits h5 hn with h | h
  · omega
  · omega

end Collatz.Carry.Forced
