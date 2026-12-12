import Collatz.CarryExperiment

/-!
# Realizing a public congruence by a physical inverse word

A pending final gap provides the extra digit needed to certify that
the last retained vertex is a unit. At each block this gap absorbs
the new displacement and a fresh terminal gap becomes pending.
-/

namespace Collatz.Carry.Adaptive
noncomputable section
open Finset

def Certified (d : Frame) (n : ℕ) : Prop :=
  ∀ x : d.base.Ω, ∃ (w : List ℕ) (e : ℕ), Positive w ∧ 0 < e ∧
    w.length = n ∧ w.sum + e = d.paid (d.base.obs x) + 1 ∧
    (code (w ++ [e]) : ℤ) = d.publicNum (d.base.obs x) + 3^(n+1) * d.base.z x

theorem initial_certified : Certified initial 0 :=
  fun _ => ⟨[],1,positive_nil,by decide,rfl,rfl,by simp [initial]⟩

namespace Setup
variable (g : Setup)

private theorem code_extend (w u : List ℕ) (e : ℕ) (f : Bool) :
    (code ((w ++ [e+disp f]) ++ u) : ℤ) =
      (2 : ℤ)^(disp f + u.sum) * code (w ++ [e]) +
        3^(w.length+1) * offset f u := by
  cases f <;> simp [disp,offset,code_append,pow_add] <;> ring

private theorem final_gap (w : List ℕ) (hp : Positive w) (hl : 0 < w.length) :
    ∃ (u : List ℕ) (e : ℕ), w = u ++ [e] ∧ Positive u ∧ 0 < e := by
  induction w using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton u e _ =>
    simp only [positive_append,positive_cons,positive_nil,and_true] at hp
    exact ⟨u,e,rfl,hp⟩

theorem certify_step {d : Frame} {n : ℕ} (hd : Certified d n) :
    Certified (g.advance n d) (n+g.L) := by
  intro xa
  change d.base.Ω × g.Draw at xa
  obtain ⟨x,a⟩ := xa
  obtain ⟨w,e,hp,he,hl,hs,hcode⟩ := hd x
  let z := d.base.z x
  let r := g.showDraw z a
  let u := g.nominal z a
  have hu : u.length = g.L ∧ Positive u ∧ g.expense r = disp (g.adjust r) + u.sum :=
    g.nominal_spec z a
  obtain ⟨v,f,hv,hvp,hf⟩ := final_gap u hu.2.1
    (by rw [hu.1]; have := g.adm.1; omega)
  have hvl : v.length + 1 = g.L := by simpa [hv] using hu.1
  have hus : g.expense r = disp (g.adjust r) + (v.sum+f) := by simpa [hv] using hu.2.2
  refine ⟨(w ++ [e+disp (g.adjust r)]) ++ v, f, by simp [hp,hvp,he], hf,
    by simp only [List.length_append,List.length_singleton,hl]; omega, ?_, ?_⟩
  · change _ = d.paid (d.base.obs x) + g.expense r + 1
    simp only [List.sum_append,List.sum_singleton]
    omega
  · change _ = 2^(g.expense r)*(d.publicNum (d.base.obs x) +
      (3:ℤ)^(n+1)*(g.digit r).val) + 3^(n+g.L+1)*g.nextZ z a
    rw [List.append_assoc,← hv,code_extend,hl,hcode, ← hu.2.2]
    have hnext := g.nextZ_mul z a
    change (g.q:ℤ) * g.nextZ z a = 2^(g.expense r)*z +
      offset (g.adjust r) u + g.correction r at hnext
    rw [show (3:ℤ)^(n+g.L+1) = 3^(n+1) * g.q by
      rw [show n+g.L+1 = n+1+g.L by omega,pow_add]
      simp [q], mul_assoc ((3:ℤ)^(n+1)) (g.q : ℤ), hnext]
    unfold correction
    change 2^(g.expense r)*(d.publicNum (d.base.obs x) + 3^(n+1)*z) + _ = _
    ring

theorem certified (j : ℕ) : Certified (g.process j) (j*g.L) := by
  induction j with
  | zero => simpa [process] using initial_certified
  | succ j ih =>
    rw [process,Nat.succ_mul]
    exact g.certify_step ih

end Setup

def gap (d : Frame) (x : ℕ) (o : d.base.O) : ℤ :=
  2^(d.paid o+1)*(x:ℤ) - d.publicNum o

def accept (d : Frame) (n x : ℕ) (o : d.base.O) : ℝ :=
  if (3:ℤ)^(n+1) ∣ gap d x o then 1 else 0

private theorem cost_of_pending {w : List ℕ} {e x : ℕ} (hp : Positive w)
    (hc : 2^(w.sum+e) * x ≡ code (w ++ [e]) [MOD 3^(w.length+1)]) :
    minCost w.length x ≤ w.sum := by
  have h2 : 2^e * 2^e ≡ 1 [MOD 3] := by
    rw [← mul_pow]
    simpa using (show 2*2 ≡ 1 [MOD 3] by decide).pow e
  have hunit : 2^e % 3 ≠ 0 := by
    intro h
    rw [Nat.ModEq, Nat.mul_mod, h] at h2
    contradiction
  apply minCost_le_of_within
  apply within_of_code_mod hp hunit
  apply Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow (w.length+1) e).gcd_eq_one)
  rw [show 2^e*(2^w.sum*x) = 2^(w.sum+e)*x by rw [pow_add]; ring]
  apply hc.trans
  have hl := ((h2.symm.mul_left' (3^w.length)).add_left (2^e * code w))
  rw [code_append]
  simp only [List.sum_singleton, code_cons, code_nil, List.sum_nil, pow_zero, mul_zero,
      add_zero, mul_one,pow_succ]
  rw [show 2^e * (3^w.length * 2^e + code w) =
       2^e * code w + 3^w.length * (2^e*2^e) by ring]
  simpa only [mul_one] using hl

theorem cost_of_accepted {d : Frame} {n x : ℕ} (hd : Certified d n)
    (a : d.base.Ω) (ha : (3:ℤ)^(n+1) ∣ gap d x (d.base.obs a)) :
    minCost n x ≤ d.paid (d.base.obs a) := by
  obtain ⟨w,e,hp,he,hl,hs,hc⟩ := hd a
  rw [← hl]
  apply le_trans (b := w.sum) _ (by omega)
  apply cost_of_pending (e := e) hp
  symm
  rw [Nat.modEq_iff_dvd,hs,hl]
  push_cast
  rw [hc]
  unfold gap at ha
  rw [← sub_sub]
  exact dvd_sub ha (dvd_mul_right _ _)

private theorem accept_unique {d : Frame} {n i j : ℕ} (o : d.base.O)
    (hi : i < 3^n) (hj : j < 3^n)
    (hi' : (3:ℤ)^(n+1) ∣ gap d (3*i+2) o)
    (hj' : (3:ℤ)^(n+1) ∣ gap d (3*j+2) o) : i = j := by
  have h : 2^(d.paid o + 1)*(3*i+2) ≡ 2^(d.paid o + 1)*(3*j+2) [MOD 3^(n+1)] := by
    rw [Nat.modEq_iff_dvd]
    unfold gap at hi' hj'
    have hh := dvd_sub hj' hi'
    rw [sub_sub_sub_cancel_right] at hh
    exact hh
  have h' := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow (n+1) (d.paid o + 1)).gcd_eq_one) h
  rw [pow_succ'] at h'
  have h'' := Nat.ModEq.mul_left_cancel' (show 3 ≠ 0 by decide) (Nat.ModEq.add_right_cancel' 2 h')
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h''

private theorem accepted_cost_le {d : Frame} {n : ℕ} (hd : Certified d n) (a : d.base.Ω) :
    (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ) * accept d n (3*i+2) (d.base.obs a))
       ≤ (d.paid (d.base.obs a) : ℝ) := by
  by_cases h : ∃ i < 3^n, (3:ℤ)^(n+1) ∣ gap d (3*i+2) (d.base.obs a)
  · obtain ⟨i,hi,hj⟩ := h
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [accept,hj,ite_true,mul_one]
      exact_mod_cast (cost_of_accepted hd a hj)
    · intro j hj' hji
      have hn : ¬(3:ℤ)^(n+1) ∣ gap d (3*j+2) (d.base.obs a) :=
        fun h' => hji (accept_unique _ (mem_range.mp hj') hi h' hj)
      simp only [accept,hn,ite_false,mul_zero]
  · rw [sum_eq_zero]
    · positivity
    intro i hi
    have hn : ¬(3:ℤ)^(n+1) ∣ gap d (3*i+2) (d.base.obs a) :=
      fun h' => h ⟨i,mem_range.mp hi,h'⟩
    simp only [accept,hn,ite_false,mul_zero]

def share (d : Frame) (n x : ℕ) :=
  d.base.law.expct fun a => accept d n x (d.base.obs a)

theorem cost_total {d : Frame} {n : ℕ} (hd : Certified d n)
    (h : ∀ i, share d n (3*i+2) = 1/(3:ℝ)^n) :
    (∑ i ∈ range (3^n), (minCost n (3*i+2) : ℝ)) ≤ (3:ℝ)^n * Setup.pay d := by
  have hl := d.base.law.mono (accepted_cost_le hd)
  rw [Law.sum_expct] at hl
  have hj (i : ℕ) : (d.base.law.expct fun a =>
      (minCost n (3*i+2) : ℝ) * accept d n (3*i+2) (d.base.obs a)) =
      (minCost n (3*i+2) : ℝ) * (1/(3:ℝ)^n) :=
    (d.base.law.scale _ _).trans (congrArg _ (h i))
  simp_rw [hj] at hl
  rw [← sum_mul,mul_one_div] at hl
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hl

end
end Collatz.Carry.Adaptive
