import Collatz.CarryShift
import Collatz.CarryStep

/-! # Conditional source and noise windows -/

namespace Collatz.Carry
noncomputable section
open Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

def Runs.table {ι : Type*} {T : ι → ℕ → Stage}
    {c R L : ℕ} {θ : ℝ} (h : Runs T q c R θ) (hq : q = 3^L) (i : ι) : Table where
  v j := (T i j).V q
  e j := (T i j).E q
  vb j := (T i j).V_bound q
  eb j := (T i j).E_bound q
  mono j := (T i j).V_mono q
  extend j := (T i j).V_extend q
  shift_v j g a k := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact le_rfl
    obtain ⟨l,_⟩ := h i j a ha
    rw [Stage.V_cost, Stage.V_cost, Nat.add_comm g]
    exact l.cost_shift _ _ _ (value_support _ _ _) (value_affine_score hq _)
  shift_e j g a k := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact le_rfl
    obtain ⟨l,_⟩ := h i j a ha
    rw [Nat.add_comm g]
    exact l.cost_shift _ _ _ square_support (square_affine_score hq _)

namespace Packet
variable {O : Type} (p : Packet O)

def norm (q m : ℕ) [NeZero q] (a : p.A) :=
  normalizeNoise q m (p.power (p.summary a)) (p.noise a)

def state (q m g : ℕ) [NeZero q] (a : p.A) :=
  (p.summary a, lo q g (p.norm q m a))

def window (q m g k : ℕ) [NeZero q] (s : Stage) (μ : Law s.Ω) : Window (q^(k+1)) where
  X := s.O × ZMod (q^g)
  Y := p.S × ZMod (q^g)
  src := μ.push (s.obsLow q g)
  noise := p.law.push (p.state q m g)
  p := μ.posterior (s.obsLow q g) (Law.upper q g (k+1) s.z)
  s := p.law.posterior (p.state q m g) (Law.upper q g (k+1) (p.norm q m))

theorem window_late (q m g k : ℕ) [NeZero q] (s : Stage) (μ : Law s.Ω) :
    (p.window q m g k s μ).late q k =
      μ.raw (s.obsLow q (g+1)) (Law.digits q s.z) k (g+1) := by
  rw [Law.raw_succ _ (s.obsLow q g) _ _ _ _ (fun x y _ _ => s.obsLow_succ q g x y)]
  simp only [Window.late, window, Law.posterior, Law.block_later]
  rfl

theorem window_input (q m g k : ℕ) [NeZero q] (s : Stage) (μ : Law s.Ω) :
    (p.window q m g k s μ).input =
      μ.cost (s.obsLow q g) (Law.upper q g (k+1) s.z) sqMass :=
  (μ.cost_eq (s.obsLow q g) (Law.upper q g (k+1) s.z) sqMass).symm

end Packet

variable {s t : Stage} {r : ℕ}

namespace Stage
variable (s : Stage)

def base (q r : ℕ) [NeZero q] := s.law.push (s.obsLow q r)
def fiber (q r : ℕ) [NeZero q] := s.law.post (s.obsLow q r)
def early (q r k : ℕ) [NeZero q] (u : s.O × ZMod (q^r)) :=
  value (Law.digits q s.z) k r (s.fiber q r u).p

theorem early_expct (q r k : ℕ) [NeZero q] :
    (s.base q r).expct (s.early q r k) = s.V q r k := by
  unfold base
  rw [Law.expct_push]
  rfl

theorem early_bound (q r k : ℕ) [NeZero q] (u : s.O × ZMod (q^r)) :
    s.early q r k u ∈ Set.Icc (0:ℝ) 1 := by
  have h := value_bound (Law.digits q s.z) k r (s.fiber q r u).p
  simp only [abs_of_nonneg ((s.fiber q r u).nonneg _), Law.total] at h
  exact h

theorem raw_extend (q r i k : ℕ) [NeZero q] (μ : Law s.Ω) :
    μ.raw (s.obsLow q (r+i)) (Law.digits q s.z) k (r+i) ≤
    μ.raw (s.obsLow q r) (Law.digits q s.z) (i+k) r := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [show i.succ+k = i+(k+1) by omega, Nat.add_succ]
    refine le_trans ?_ (ih _)
    exact μ.raw_shift _ _ _ _ _ (fun x y _ _ => s.obsLow_succ q (r+i) x y)

theorem early_raw {u : s.O × ZMod (q^r)} (hu : 0 < (s.base q r).p u) (k : ℕ) :
    (s.fiber q r u).raw (s.obsLow q r) (Law.digits q s.z) k r =
    s.early q r k u := by
  rw [Law.raw_eq, Law.cost_trivial, Law.block_value]
  · rfl
  · intro x y hx hy
    exact (s.law.post_of_pos _ hu hx).1.trans (s.law.post_of_pos _ hu hy).1.symm

theorem raw_expct (q r g k : ℕ) [NeZero q] (hr : r ≤ g) :
    (s.base q r).expct (fun u =>
      (s.fiber q r u).raw (s.obsLow q g) (Law.digits q s.z) k g) = s.V q g k := by
  simp only [V_cost, Law.raw_eq]
  exact (s.law.cost_refine (s.obsLow q r) _ _ _ (fun _ _ _ _ h =>
    s.obsLow_mono h hr)).symm

end Stage

namespace Link
variable (l : Link q r s t)

def pkt (u : s.O × ZMod (q^r)) := l.draw u.1 u.2

def window (m i k : ℕ) (u : s.O × ZMod (q^r)) : Window (q^(k+1)) :=
  (l.pkt u).window q m (r+i) k s (s.fiber q r u)

theorem late_expct (m i k : ℕ) :
    (s.base q r).expct (fun u => (l.window m i k u).late q k) =
    s.V q (r+i+1) k := by
  simp only [window, Packet.window_late]
  exact s.raw_expct _ _ _ _ (by omega)

theorem input_expct (m i k : ℕ) :
    (s.base q r).expct (fun u => (l.window m i k u).input) =
    s.E q (r+i) (k+1) := by
  simp only [window, Packet.window_input]
  exact (s.law.cost_refine (s.obsLow q r) _ _ _ (fun _ _ _ _ h =>
    s.obsLow_mono h (Nat.le_add_right _ _))).symm

theorem late_le (m i k n : ℕ) (hi : i < n)
    {u : s.O × ZMod (q^r)} (hu : 0 < (s.base q r).p u) :
    (l.window m i k u).late q k ≤ s.early q r (n+k) u := by
  rw [window, Packet.window_late, ← s.early_raw hu]
  refine (s.raw_extend _ _ (i+1) _ _).trans ?_
  exact Law.mono _ fun _ => value_mono _ (Nat.add_le_add_right hi _) _ _

end Link
end
end Collatz.Carry
