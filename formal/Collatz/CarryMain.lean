import Collatz.CarryLower

/-!
# Uniform first-digit averaging in finite affine chains

At each date, the chain has a public observation and a hidden integer.
The assumptions concern only the finite weighted transition experiments
in 'Runs'. The scale choices in this proof are independent of the initial
experiment. No probability measure on infinite sequences is used.
-/

namespace Collatz.Carry
noncomputable section

theorem Runs.has_segment {ι : Type*} {T : ι → ℕ → Stage}
    {q c R L r d e : ℕ} [NeZero q] {θ x η : ℝ}
    (h : Runs T q c R θ) (hq : q = 3^L) (hr : 0 < r) (hR : R ≤ r)
    (hd : 0 < d) (he : r = d*e) (hx : 0 < x) (hx' : x ≤ 1)
    (ht : PredictAt q c r e θ x) (hη : 0 < η) (i : ι) (k : ℕ) :
    Nonempty (Segment (h.table hq i) c k r (1 / (2*d)) η (2*((q^(k+1):ℕ):ℝ)^4 / η)) := by
  choose l hl using fun j => h i j r hr
  let m := r+c*r+k+1
  refine ⟨⟨fun j => (l j).score m k, fun j => (l j).score_bound m k, ?_, ?_⟩⟩
  · intro j
    have hd' : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hf : (1 / (2*(d:ℝ))) * r = e/2 := by
      rw [he, Nat.cast_mul]
      field_simp
    rw [hf]
    exact (l j).score_lower hq (by unfold m; omega) (hl j hR) hx hx' ht k
  · intro j a ha
    exact (l j).score_upper hq ha (by unfold m; omega) hη

/-- The average conditional distance of the first hidden residue from
uniform tends to zero, uniformly over the initial index. -/
theorem first_small {ι : Type*} (T : ι → ℕ → Stage)
    {q c R L : ℕ} [NeZero q] {θ : ℝ}
    (hq : q = 3^L) (hc : 1 ≤ c) (hθ : 0 < θ) (hθ' : θ < 1)
    (hrun : Runs T q c R θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ i N, N₀ ≤ N → mean N (fun j => first q (T i j)) ≤ ε := by
  obtain ⟨x,d,M,hx,hx',hd,hM⟩ := predictor_scales hθ hθ' (NeZero.pos q) hc
  let t (u : ι × ℕ) := hrun.table hq u.1
  let γ := 1 / (2*(d:ℝ))
  have hγ : 0 < γ := by unfold γ; positivity
  have seg (k : ℕ) (_ : 1 ≤ k) (η : ℝ) (hη : 0 < η) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, ∃ r N : ℕ, B ≤ r ∧
        ∀ u : ι × ℕ, N ≤ u.2 → Nonempty (Segment (t u) c k r γ η C) := by
    refine ⟨2*((q^(k+1):ℕ):ℝ)^4/η, by positivity, ?_⟩
    intro B
    let e := M+R+B+1
    have he : e ≤ d*e := Nat.le_mul_of_pos_left e hd
    have ht : PredictAt q c (d*e) e θ x :=
      fun w => hM e (by unfold e; omega) _ w le_rfl
    refine ⟨d*e,0,by unfold e at *; omega, ?_⟩
    intro u _
    exact hrun.has_segment hq (by unfold e at *; omega)
      (by unfold e at *; omega) hd rfl hx hx' ht hη u.1 k
  obtain ⟨N₀,hN⟩ := small_first Prod.snd t c hc γ hγ seg ε hε
  refine ⟨N₀,fun i N h => ?_⟩
  have hv : (fun j => first q (T i j)) = fun j => (t (i,N)).v j 0 1 :=
    funext fun j => ((T i j).V_first q).symm
  rw [hv]
  exact hN (i,N) h

end
end Collatz.Carry
