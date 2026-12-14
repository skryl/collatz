import Collatz.SixDigits
import Collatz.TripleTree

/-!
# Affine forms in the middle coordinate

An odd stride supplies every residue modulo 64. Each other lane
has multiplier either 3^k or its inverse 43^k modulo 64. Both are
1 or 3 modulo eight.
-/
namespace Collatz

private theorem bit_pair (x : Nat) {m : Nat} (hm : 0<m) :
    x%(m*2)=x%m ∨ x%(m*2)=x%m+m := by
  have hx := Nat.mod_lt x (by omega : 0<m*2)
  have hc := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right m 2)
  by_cases he : x%(m*2)<m
  · rw [Nat.mod_eq_of_lt he] at hc
    exact .inl hc
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt he),Nat.mod_eq_of_lt (by omega)] at hc
    omega

theorem OddStride.residue {f : Nat → Nat} (h : OddStride f) (k y : Nat) :
    ∃ i, f i%2^k = y%2^k := by
  induction k with
  | zero => exact ⟨0,by simp; omega⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    by_cases he : f i%2^(k+1)=y%2^(k+1)
    · exact ⟨i,he⟩
    have hp := Nat.two_pow_pos k
    have ha := bit_pair (f i) hp
    have hb := bit_pair y hp
    rw [Nat.pow_succ] at he ⊢
    obtain ⟨x,m,hm,hf⟩ := h
    have eq : f (i+2^k) = f i+2^k+(m/2)*(2^k*2) := by
      rw [hf,hf,Nat.mul_add]
      have : m*2^k=(m/2)*(2^k*2)+2^k := by
        have h₁ : m=m/2*2+1 := by omega
        conv => lhs; rw [h₁]
        grind
      omega
    refine ⟨i+2^k,?_⟩
    rw [eq,Nat.add_mul_mod_self_right,Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2^k<2^k*2)]
    have hr := Nat.mod_lt (f i) hp
    by_cases e : f i%(2^k*2)=f i%2^k
    · rw [e,Nat.mod_eq_of_lt (by omega : f i%2^k+2^k<2^k*2)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

private theorem multiplier_eight (n k : Nat) (h : n%8=3) : n^k%8=1 ∨ n^k%8=3 := by
  rw [Nat.pow_mod,h]
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem inverse_sixtyfour (k : Nat) : (43: Int)^k * 3^k %64 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ,Int.pow_succ,
      show (43:Int)^k*43*(3^k*3) = (43^k*3^k)*129 by grind]
    omega

private theorem nat_translate (a x y : Nat) (c : Int)
    (he : (x:Int)%64 = ((a:Int)*y+c)%64) : x%64=(a*y+(c%64).toNat)%64 := by
  rw [Int.add_emod] at he
  have h : ((a*y : Nat):Int) = (a:Int)*y := by simp
  omega

theorem Paired.mod_form {s : Offset} {x y : Lane} (h : Paired s x y) :
    ∃ a c : Nat, (a%8=1 ∨ a%8=3) ∧ ∀ i, x.f i%64=(a*y.f i+c)%64 := by
  rcases h with h|h
  · refine ⟨43^s.gap,(-43^(s.gap)*s.delta%64).toNat,multiplier_eight _ _ (by decide),fun i => ?_⟩
    apply nat_translate
    have he := h.2 i
    unfold Offset.relates at he
    rw [he,show ((43^s.gap:Nat):Int)=(43:Int)^s.gap by simp,
      show (43:Int)^s.gap*(3^s.gap*x.f i+s.delta) + -43^s.gap*s.delta =
        (43^s.gap*3^s.gap)*x.f i by grind,
      Int.mul_emod,inverse_sixtyfour,Int.one_mul,Int.emod_emod]
  · refine ⟨3^s.gap,(s.delta%64).toNat,multiplier_eight _ _ (by decide),fun i => ?_⟩
    apply nat_translate
    have he := h.2 i
    unfold Offset.relates at he
    rw [he,show ((3^s.gap:Nat):Int)=(3:Int)^s.gap by simp]

def Offset.Deep (s : Offset) := 3^s.gap%32=1 ∧ s.delta%32=0

theorem Ahead.deep {s : Offset} {x y : Lane} (h : Ahead s x y)
    (he : ∀ i, x.f i%32=y.f i%32) : s.Deep := by
  have hs (n : Nat) (hn : n<32) :
      ((3:Int)^s.gap*n+s.delta)%32=n := by
    obtain ⟨i,hi⟩ := x.stride.residue 5 n
    change x.f i%32=n%32 at hi
    rw [Nat.mod_eq_of_lt hn] at hi
    have hp := he i
    have hg := congrArg (fun v : Int => v%32) (h.2 i)
    change (y.f i:Int)%32=((3:Int)^s.gap*x.f i+s.delta)%32 at hg
    rw [Int.add_emod,Int.mul_emod,show (x.f i:Int)%32=n by omega] at hg
    rw [Int.add_emod,Int.mul_emod,show (n:Int)%32=n by omega]
    omega
  have h₀ := hs 0 (by decide)
  have h₁ := hs 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.mul_zero,Int.zero_add,Int.mul_one] at h₀ h₁
  have : ((3^s.gap:Nat):Int)=(3:Int)^s.gap := by simp
  unfold Offset.Deep
  omega

theorem Paired.deep {s : Offset} {x y : Lane} (h : Paired s x y)
    (he : ∀ i, x.f i%32=y.f i%32) : s.Deep := by
  rcases h with h|h
  · exact h.deep he
  · exact h.deep fun i => (he i).symm


def NoMiddleBits (x y z : Lane) : Prop :=
  ∀ i t, t<6 → digitEnd t (x.f i)%2=digitEnd t (y.f i)%2 ∨
    digitEnd t (z.f i)%2=digitEnd t (y.f i)%2

private theorem form_parity {x y : Lane} {a c : Nat} (ha : a%8=1 ∨ a%8=3)
    (h : ∀ i, x.f i%64=(a*y.f i+c)%64) :
    c%2=0 ↔ x.bit 0=y.bit 0 := by
  have he : x.f 0%2=(a*y.f 0+c)%2 := by have := h 0; omega
  rw [Nat.add_mod,Nat.mul_mod,show a%2=1 by omega,Nat.one_mul] at he
  unfold Lane.bit
  omega

theorem NoMiddleBits.deep {s r : Offset} {x y z : Lane}
    (h : NoMiddleBits x y z) (hs : Paired s x y) (hr : Paired r z y)
    (he : x.bit 0≠y.bit 0) : r.Deep := by
  obtain ⟨a,c,ha,hc⟩ := hs.mod_form
  obtain ⟨b,d,hb,hd⟩ := hr.mod_form
  have hx : c%2=1 := by have := form_parity ha hc; omega
  have hz : d%2=0 := (form_parity hb hd).mpr ((h 0 0 (by decide)).resolve_left he)
  have hq : (ParityCell.mk a c b d).Quiet := by
    intro t ht n
    obtain ⟨i,hi⟩ := y.stride.residue 6 n
    change y.f i%64=n%64 at hi
    have h₁ : x.f i%64=(a*n+c)%64 := by rw [hc]; simp [Nat.add_mod,Nat.mul_mod,hi]
    have h₂ : z.f i%64=(b*n+d)%64 := by rw [hd]; simp [Nat.add_mod,Nat.mul_mod,hi]
    have h₃ := h i t ht
    rw [digit_bit_congr h₁ ht,digit_bit_congr hi ht,digit_bit_congr h₂ ht] at h₃
    exact h₃
  obtain ⟨hu,hv⟩ := six_digits ha hb hx hz hq
  change b%32=1 at hu
  change d%32=0 at hv
  apply hr.deep
  intro i
  have h₁ : z.f i%32=(b*y.f i+d)%32 := by have := hd i; omega
  rw [h₁,Nat.add_mod,Nat.mul_mod,hu,hv,Nat.one_mul]
  omega

end Collatz
