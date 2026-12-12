import Collatz.CarryWindow
import Collatz.CarrySupported

/-! # Recovering a packet from its summary and normalized high digits -/

namespace Collatz.Carry
open Finset
open scoped Classical
noncomputable section

private theorem short_unique {a b n : ℤ}
    (ha : 2 * |a| < n) (hb : 2 * |b| < n) (hd : n ∣ b - a) : a = b := by
  have h : |b-a| < |n| := by
    have hp : 0 < n := lt_of_le_of_lt (by positivity) ha
    rw [abs_of_pos hp]
    linarith only [ha,hb,abs_sub b a]
  have hh : (b-a).natAbs < n.natAbs := by
    exact_mod_cast (show ((b-a).natAbs:ℤ) < (n.natAbs:ℤ) by simpa using h)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hh)).symm

namespace Packet
variable {O : Type} (p : Packet O) {q : ℕ} [NeZero q] {m L r n c : ℕ}

def Div (q r : ℕ) : Prop :=
  ∃ x : ℤ, ∀ a, 0 < p.law.p a → (q : ℤ)^r ∣ p.num x a

def word (q m r n : ℕ) [NeZero q] (a : p.A) (i : Fin n) :=
  symbol q (r+i.val) (p.norm q m a)

theorem norm_start (hq : q = 3^L) (hp : p.Div q r) (hm : r ≤ m)
    {a b : p.A} (ha : 0 < p.law.p a) (hb : 0 < p.law.p b)
    (hs : p.summary a = p.summary b) :
    lo q r (p.norm q m a) = lo q r (p.norm q m b) := by
  unfold norm
  rw [hs, noise_low hq hm,lo_dvd]
  obtain ⟨x,hx⟩ := hp
  have he : p.noise b - p.noise a = p.num x b - p.num x a := by
    simp only [num, hs]
    ring
  rw [he]
  exact dvd_sub (hx b hb) (hx a ha)

theorem norm_digits (hq : q = 3^L) (hp : p.Div q r) (hm : r ≤ m)
    {a b : p.A} (ha : 0 < p.law.p a) (hb : 0 < p.law.p b)
    (hs : p.summary a = p.summary b)
    (j : ℕ) (hj : j ≤ n)
    (he : ∀ i : Fin n, i.val < j → p.word q m r n a i = p.word q m r n b i) :
    lo q (r+j) (p.norm q m a) = lo q (r+j) (p.norm q m b) := by
  induction j with
  | zero => exact p.norm_start hq hp hm ha hb hs
  | succ j ih =>
    rw [Nat.add_succ, lo_succ]
    exact ⟨ih (by omega) (fun i hi => he i (by omega)),
      he ⟨j,hj⟩ (by simp)⟩

theorem word_inj {θ : ℝ} (hq : q = 3^L) (hp : p.Div q r) (hm : r+c*r ≤ m)
    (hg : p.Good q c r θ)
    (a b : p.A) (ha : 0 < p.law.p a) (hb : 0 < p.law.p b)
    (hs : p.summary a = p.summary b) (he : p.word q m r (c*r) a = p.word q m r (c*r) b) :
    a = b := by
  have hd := p.norm_digits hq hp (by omega : r ≤ m) ha hb hs (c*r)
    (le_refl (c*r)) (fun i _ => congrFun he i)
  unfold norm at hd
  rw [hs,noise_low hq hm] at hd
  exact hg.1 a b ha hb hs (short_unique (hg.2.1 a ha) (hg.2.1 b hb)
    (lo_dvd.mp (lo_mono hd (Nat.le_add_left _ _))))

theorem state_causal (hq : q = 3^L) (hp : p.Div q r) (hm : r ≤ m)
    (j : Fin n) (a b : p.A) (ha : 0 < p.law.p a) (hb : 0 < p.law.p b)
    (hs : p.summary a = p.summary b)
    (he : ∀ i < j, p.word q m r n a i = p.word q m r n b i) :
    p.state q m (r+j.val) a = p.state q m (r+j.val) b :=
  Prod.ext hs (p.norm_digits hq hp hm ha hb hs j.val j.isLt.le (fun i hi => he i hi))

end Packet

variable {q : ℕ} [NeZero q]

theorem Law.push_twice {G B A : Type*} [Fintype G] [Fintype B] [Fintype A]
    [DecidableEq G] [DecidableEq B] (μ : Law A) (f : A → G) (g : G → B) :
    (μ.push f).push g = μ.push (fun x => g (f x)) := by
  apply Law.ext
  intro b
  let h (y : B) := if y = b then (1:ℝ) else 0
  have eq (ν : Law B) : ν.p b = ν.expct h := by simp [Law.expct,h]
  rw [eq,eq (μ.push _),Law.expct_push,Law.expct_push,Law.expct_push]

theorem Law.symbol_failure {A : Type*} [Fintype A] (μ : Law A) (g k : ℕ) (z : A → ℤ) :
    uncertainty (digit q 0) (μ.push (Law.upper q g (k+1) z)).p =
      failure (μ.push (fun a => symbol q g (z a))).p := by
  have he : (fun a => digit q 0 (Law.upper q g (k+1) z a)) =
      (fun a => symbol q g (z a)) := funext fun a => digit_part _ (Nat.succ_pos k)
  rw [Law.uncertainty_eq,Law.push_twice,he]

theorem Packet.window_info {O : Type} (p : Packet O) (s : Stage) (μ : Law s.Ω)
    (q m g k : ℕ) [NeZero q] :
    (p.window q m g k s μ).info q =
      p.law.cost (p.state q m g) (fun a => symbol q g (p.norm q m a)) failure := by
  rw [Law.cost_eq]
  simp only [Window.info,window,Law.posterior,Law.symbol_failure]
  rfl

end
end Collatz.Carry
