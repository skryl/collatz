import Collatz.CarryExact

/-! # A sharp cut for exact cost and terminal congruence -/

namespace Collatz.Carry
open Filter
open scoped Topology

private theorem start_unit {n s x : ℕ} (h : Within n s x) : x % 3 ≠ 0 := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨e,y,_,_,he,_⟩ := h
    intro h₀
    have h' := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h₀) (2^e)
    rw [he] at h'
    omega

private theorem trim {n m s x : ℕ} (h : Within n s x) (hm : m ≤ n) :
    Within m s x := by
  induction m generalizing n s x with
  | zero => exact start_unit h
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨e,y,hp,hs,hxy,hy⟩ := h
      exact ⟨e,y,hp,hs,hxy,ih hy (by omega)⟩

theorem worst_mono : Monotone worst :=
  fun _ n h => worst_le fun x hx => trim (covers_worst n x hx) h

/-- Exact costs above one common threshold can each achieve all terminal
unit residues, independently of the supplied positive unit. -/
def ExactAbove (n s g : ℕ) : Prop :=
  ∀ x a : ℕ, x % 3 ≠ 0 → a % 3 ≠ 0 → ∀ t ≥ s, Arrives x n t a g

theorem ExactAbove.covers {n s g : ℕ} (h : ExactAbove n s g) : Covers n s :=
  fun x hx => (h x 1 hx (by decide) s le_rfl).within

theorem exact_above {n s g : ℕ} (hn : 2 ≤ n) (hg : 0 < g)
    (hs : worst n + 2*3^(g+1) < s) : ExactAbove n s g := by
  intro x a hx ha t ht
  have he := worst_mono (Nat.sub_le n 2)
  have h := arrive_all (n := n-2) (s := t) hx ha hg (by omega)
  rwa [Nat.sub_add_cancel hn] at h

/-- The same entropy cut controls all exact totals at or above the
rational budget, uniformly in every terminal modulus 3^g = o(n). -/
theorem rational_exact {a b : ℕ} (hb : 0 < b) (hba : b < a)
    (g : ℕ → ℕ) (hg : ∀ n, 0 < g n)
    (hmod : Tendsto (fun n : ℕ => (3:ℝ)^(g n)/n) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, ExactAbove n (a*n/b) (g n)) ↔ threshold a b < a^a := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and h).exists
    exact (rational_cut hb hba).mp
      ⟨n,hn,(Nat.le_div_iff_mul_le hb).mp (worst_le he.covers)⟩
  · intro h
    obtain ⟨x,hx,_,he⟩ := root_exists
    have h₁ := (by norm_num : (1:ℝ) < 8/5).trans hx
    have ht : x < (a:ℝ)/b := by
      by_contra! hx'
      have hp : 1 < (a:ℝ)/b :=
        (one_lt_div (by positivity : (0:ℝ)<b)).mpr (by exact_mod_cast hba)
      exact ((lt_entropy_iff hb hba).mpr h).not_ge
        ((entropy_strictMono.monotoneOn hp h₁ hx').trans_eq he)
    have H : Tendsto (fun n : ℕ =>
        (↑(worst n + 2*3^(g n+1) + 1) : ℝ) / n) atTop (𝓝 x) := by
      have hz : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hh := ((worst_limit h₁ he).add (hmod.const_mul 6)).add hz
      simp only [mul_zero,add_zero] at hh
      refine hh.congr' (Eventually.of_forall fun n => ?_)
      push_cast
      rw [pow_succ]
      ring
    filter_upwards [H.eventually_lt_const ht,eventually_ge_atTop 2] with n hn h₂
    apply exact_above h₂ (hg n)
    apply (Nat.le_div_iff_mul_le hb).mpr
    have ht' := (div_lt_div_iff₀ (by positivity : (0:ℝ)<n)
      (by positivity : (0:ℝ)<b)).mp hn
    exact_mod_cast ht'.le

theorem rational_exact_fixed {a b g : ℕ} (hb : 0 < b) (hba : b < a) (hg : 0 < g) :
    (∀ᶠ n : ℕ in atTop, ExactAbove n (a*n/b) g) ↔ threshold a b < a^a :=
  rational_exact hb hba (fun _ => g) (fun _ => hg)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end Collatz.Carry
