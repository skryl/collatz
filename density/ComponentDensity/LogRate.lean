import Collatz
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Real exponents for counts on prefixes

For a positive exponent s, LogRate P s means that the number of
members below X is O(X / (log₂ X)^s). We compare the real power to
the integer bounds at X = 2^(u^(2p)).
-/
namespace Collatz

def LogRate (P : ℕ → Prop) (s : ℝ) : Prop :=
  ∃ C N : ℕ, ∀ X : ℕ, N≤X →
    Real.logb 2 X ^ s * (tally P 0 X : ℝ) ≤ (C:ℝ)*X

theorem LogRate.mono {P : ℕ → Prop} {s t : ℝ} (h : LogRate P t) (hs : s≤t) :
    LogRate P s := by
  obtain ⟨C,N,hC⟩ := h
  refine ⟨C,N+2,fun X hx => ?_⟩
  have he : 1≤Real.logb 2 X := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2≤X))
  exact le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le he hs) (by positivity)) (hC _ (by omega))

theorem logRate_empty {P : ℕ → Prop} (h : ∀ n, ¬ P n) (s : ℝ) : LogRate P s := by
  refine ⟨0,0,fun X _ => ?_⟩
  simp [tally_zero (P := P) (s := 0) (n := X) (fun _ _ => h _)]

private theorem power_score {u p X : ℕ} {s : ℝ} (hu : 1≤u) (hx : 2^(u^(2*p))≤X)
    (hs : 0≤s) (hp : (p:ℝ)+4≤2*p*s) :
    (u:ℝ)^(p+4) ≤ Real.logb 2 X ^ s := by
  have hl : ((u:ℝ)^(2*p)) ≤ Real.logb 2 X := by
    have e : (2:ℝ)^(u^(2*p))≤X := by exact_mod_cast hx
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) e
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at he
    exact_mod_cast he
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hl hs)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu)
  push_cast
  exact hp

theorem LogRate.saving {P : ℕ → Prop} {s : ℝ} (h : LogRate P s) (hs : 1/2<s) :
    ∃ p : ℕ, 4≤p ∧ LogSaving p P := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/(2*s-1))
  let p := k+4
  have hp : (p:ℝ)+4≤2*p*s := by
    have hh : 4/(2*s-1)<(p:ℝ) := hk.trans_le (by exact_mod_cast (by unfold p; omega : k≤p))
    have h' := (div_lt_iff₀ (by linarith : 0<2*s-1)).mp hh
    linarith only [h']
  obtain ⟨C,N,hC⟩ := h
  refine ⟨p,by unfold p; omega,C,N+1,fun u hu X hx => ?_⟩
  have hu' : u≤u^(2*p) :=
    le_trans (by simp : u≤u^1) (Nat.pow_le_pow_right (by omega) (by unfold p; omega))
  have hn : N≤X := le_trans (by omega : N≤u^(2*p))
    (le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hx)
  have hg := power_score (by omega : 1≤u) hx (by linarith : 0≤s) hp
  have ht := le_trans (mul_le_mul_of_nonneg_right hg
    (by positivity : 0≤(tally P 0 X:ℝ))) (hC X hn)
  exact_mod_cast ht

private theorem scale_choice {X : ℕ} (hx : 2≤X) :
    ∃ H : ℕ, 0<H ∧ 2^(H*H)≤X ∧ X<2^((H+1)*(H+1)) := by
  have hw : X<2^(X*X) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨H,_,hl,hu⟩ := crossing (P := fun k => X<2^(k*k)) (by simp; omega) hw
  refine ⟨H,?_,by omega,hu⟩
  by_contra! h
  have : H=0 := by omega
  subst H
  norm_num at hu
  omega

theorem half_rate {P : ℕ → Prop}
    (h : ∃ C : ℕ, ∀ H : ℕ, 0<H → CountBound P H C (2^(H*H))) :
    LogRate P (1/2) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨2*C,2,fun X hx => ?_⟩
  obtain ⟨H,hH,hl,hu⟩ := scale_choice hx
  have hX : 1≤(X:ℝ) := by exact_mod_cast (by omega : 1≤X)
  have hd : Real.logb 2 X≤((H:ℝ)+1)^(2:ℕ) := by
    have h' : (X:ℝ)≤2^((H+1)*(H+1)) := by exact_mod_cast hu.le
    have hd' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hd'
    push_cast at hd'
    rwa [pow_two]
  have hr : Real.logb 2 X ^ ((1:ℝ)/2)≤(H:ℝ)+1 := by
    apply le_trans (Real.rpow_le_rpow (Real.logb_nonneg (by norm_num) hX) hd (by norm_num))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hg : (H+1)*tally P 0 X ≤ 2*C*X := by
    calc
      _ ≤ (2*H)*tally P 0 X := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2*C*X := by rw [Nat.mul_assoc,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hC H hH _ hl)
  apply le_trans (mul_le_mul_of_nonneg_right hr (by positivity))
  exact_mod_cast hg

theorem parity_half_rate : LogRate ParityTest (1/2) := half_rate parity_upper

theorem logRate_criterion (hd : DenseComponents) (s : ℝ) :
    LogRate ParityTest s ↔ s≤1/2 ∨ Conjecture := by
  constructor
  · intro h
    by_cases hs : s≤1/2
    · exact .inl hs
    obtain ⟨p,hp,he⟩ := h.saving (lt_of_not_ge hs)
    exact .inr ((rate_criterion hd hp).mpr he)
  · rintro (hs|h)
    · exact parity_half_rate.mono hs
    · exact logRate_empty (parity_empty h) _

end Collatz
