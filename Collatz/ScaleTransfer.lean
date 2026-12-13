import Collatz.AcrossThree
import Collatz.ScaleGrid

/-!
# Comparing one large prefix with a much smaller prefix

At a common relative position, carry the smaller prefix's color down
through the candidate exponents, then back through the exact binary
prefix. All possible exponents are tested, avoiding any independence
assumption between the prefix digits and the exceptional set.
-/
namespace Collatz

def BandVisit (F : Nat → Prop) (u v n : Nat) : Prop :=
  ∃ j, 8*(v*v)-u*v≤j ∧ j≤8*(v*v)+u*v ∧
    Nearby F (u*u+12) (scaled (2^(16*(v*v))) n j)

def BandFault (P E : Nat → Prop) (u v n : Nat) : Prop := BandVisit (Fault P E) u v n

def Discard (S P E : Nat → Prop) (u v n : Nat) : Prop :=
  Atypical u v n ∨ Changes S n ∨ BandFault P E u v n

theorem endpoint_close {t n a : Nat} (ha : digitShift t n<a*2^t) :
    scaled (2^t) n (digitCount t n) ≤ digitEnd t n ∧
    digitEnd t n ≤ scaled (2^t) n (digitCount t n)+a := by
  let d := digitCount t n
  have he : digitEnd t n * 2^t=3^d*n+digitShift t n := by
    rw [Nat.mul_comm]; exact digit_identity t n
  have hr := (div_bounds (i := 3^d*n) (Nat.two_pow_pos t)).2
  change 3^d*n/2^t≤digitEnd t n ∧ digitEnd t n≤3^d*n/2^t+a
  constructor
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.succ_mul (digitEnd t n)]
    have := Nat.two_pow_pos t
    omega
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [Nat.succ_mul (3^d*n/2^t)] at hr
    rw [Nat.succ_mul (3^d*n/2^t+a),Nat.add_mul]
    omega

theorem CopiedColor.transfer {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {u v n m : Nat} (h : ¬ Discard S P E u v n)
    (hl : scaled (2^(16*(v*v))) n (8*(v*v)+u*v) ≤ m)
    (hu : m ≤ scaled (2^(16*(v*v))) n (8*(v*v)+u*v)+2) (hm : P m) : P n := by
  have ht : ¬ Atypical u v n := fun e => h (.inl e)
  have ha : ¬ BandFault P E u v n := fun e => h (.inr (.inr e))
  have hs : S n ↔ S (n+1) := Classical.byContradiction fun e => h (.inr (.inl e))
  obtain ⟨hq,hq'⟩ := typical_count ht
  have htop := (quiet_interval
    (fun e => ha ⟨_,Nat.le_trans hq hq',Nat.le_refl _,e⟩) hl (by omega)).1.mp hm
  have hbottom := hc.descend (r := u*u+12) (by omega) (Nat.two_pow_pos _) hq'
    (fun j hj hj' e => ha ⟨j,Nat.le_trans hq hj,hj',e⟩) htop
  obtain ⟨hx,hy⟩ := endpoint_close (typical_shift ht)
  have hp := (quiet_interval (fun e => ha ⟨_,hq,hq',e⟩) hx (by omega)).1.mpr hbottom
  have hh := (hc.inv.digits _ _).mp (hc.inner _ hp)
  exact hc.pair n hh (hs.mp hh)

theorem CopiedColor.compare {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {u v N Y X : Nat} (hn : 0<N) (hy : 0<Y)
    (hab : 3^(8*(v*v)+u*v)≤2^(16*(v*v)))
    (hx : X=Y*2^(16*(v*v))/3^(8*(v*v)+u*v)) :
    loss P N X * Y ≤ loss P N Y * X + tally (Discard S P E u v) 0 X * (N*Y) := by
  apply loss_compare hn
  intro i hi he
  obtain ⟨hl,hu⟩ := align_grid (Nat.pow_pos (by decide)) hab hy hx hi
  exact hc.transfer he hl hu

theorem band_bound {F : Nat → Prop} {W C L X u v : Nat}
    (h : CountBound F W C L) (hv : u≤v)
    (hr : u*u+12≤L) (hb : 3^(8*(v*v)+u*v)≤2^(16*(v*v)))
    (hx : L*2^(16*(v*v)) ≤ X*3^(8*(v*v)-u*v)) :
    W*tally (BandVisit F u v) 0 X ≤ (2*(u*v)+1)*(8*(u*u+12)*C*X) := by
  have h₀ := Nat.mul_le_mul_right v hv
  have he : 8*(v*v)+u*v=8*(v*v)-u*v+2*(u*v) := by omega
  unfold BandVisit
  rw [he]
  apply tally_band
  intro j hj hj'
  rw [← he] at hj'
  exact h.resample (by omega) hr (Nat.pow_pos (by decide))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) hj') hb)
    (Nat.le_trans hx (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)))

private theorem band_arith {p u v C X : Nat} (hu : 4≤u) (hv : 0<v) (hv' : v=u^p) :
    u*((2*(u*v)+1)*(8*(u*u+12)*C*X)) ≤ u^(p+4)*(48*C*X) := by
  have hu₁ : 1≤u*v := Nat.mul_pos (by omega) hv
  have hu₂ := Nat.mul_le_mul hu hu
  calc
    _ ≤ u*((3*(u*v))*(8*(2*(u*u))*C*X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega))))
    _ = _ := by rw [Nat.pow_add,← hv']; grind

theorem discard_bound {S P E : Nat → Prop} {p u v C D L X : Nat}
    (h : CountBound (Fault P E) (u^(p+4)) C L)
    (g : CountBound (Changes S) u D (2^(u*u))) (hu : 4≤u) (hv : u≤v) (hv' : v=u^p)
    (hr : u*u+12≤L) (hb : 3^(8*(v*v)+u*v)≤2^(16*(v*v)))
    (hx : L*2^(16*(v*v)) ≤ X*3^(8*(v*v)-u*v)) (hX : 2^(16*(v*v)) ≤ X) :
    u*tally (Discard S P E u v) 0 X ≤ (232+(D+48*C))*X := by
  have g' : CountBound (Changes S) u D (2^(16*(v*v))) := by
    have := Nat.mul_le_mul hv hv
    exact fun M hM => g M (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hM)
  have e := atypical_bound (by omega : 0<u) (by omega : 0<v)
  have b : CountBound (BandFault P E u v) u (48*C) X := by
    intro Z hz
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<u) : 0<u^(p+4))
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left u (band_bound h hv hr hb
      (Nat.le_trans hx (Nat.mul_le_mul_right _ hz)))) (band_arith hu (by omega) hv')
  exact (CountBound.union (L := X) (fun Z hz => e _ (Nat.le_trans hX hz))
    (CountBound.union (fun Z hz => g' _ (Nat.le_trans hX hz)) b)) X (Nat.le_refl _)

end Collatz
