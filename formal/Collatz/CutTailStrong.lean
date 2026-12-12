import Collatz.CutTailOverlap

/-!
# A piecewise rational bound for the inverse-offset tail

After taking inverse square roots the seven candidate prices are affine.
A certificate on any interval consists of one affine lower bound for
each denominator, chosen once at both endpoints. Convexity of inverse
squares in homogeneous coordinates fills the whole interval, including
an unbounded last interval.
-/

namespace Collatz.Cut.Tail
open Finset
open scoped Classical

namespace Strong

noncomputable section

private def line (i : ℕ) (u v : ℝ) : ℝ :=
  match i with
  | 0 => 200000*v
  | 1 => 64300*u + 167850*v
  | 2 => 76500*u + 148330*v
  | 3 => 79920*u + 138412*v
  | 4 => 81060*u + 132883*v
  | 5 => 81500*u + 129363*v
  | _ => 81660*u + 127123*v

private def top (u v : ℝ) : ℝ :=
  max (line 0 u v) (max (line 1 u v) (max (line 2 u v)
    (max (line 3 u v) (max (line 4 u v) (max (line 5 u v) (line 6 u v))))))

private theorem lt_line (i : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < line i u v := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp only [line]; positivity

private theorem le_top (i : ℕ) (u v : ℝ) : line i u v ≤ top u v := by
  unfold top
  match i with
  | 0 => exact le_max_left _ _
  | 1 => exact le_max_of_le_right (le_max_left _ _)
  | 2 => exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  | 3 => exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  | 4 => exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  | 5 => exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  | _ + 6 => exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))

private theorem line_add (i : ℕ) (u v x y a b : ℝ) :
    line i (a*u+b*x) (a*v+b*y) = a*line i u v + b*line i x y := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp only [line]; ring

private theorem top_add (u v x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    top (a*u+b*x) (a*v+b*y) ≤ a*top u v + b*top x y := by
  have h (i : ℕ) : line i (a*u+b*x) (a*v+b*y) ≤ a*top u v + b*top x y := by
    rw [line_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_top _ _ _) ha)
      (mul_le_mul_of_nonneg_left (le_top _ _ _) hb)
  exact max_le (h 0) (max_le (h 1) (max_le (h 2) (max_le (h 3) (max_le (h 4) (max_le (h 5) (h 6))))))

private theorem blend {a b p q f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hf : 0 < f) (hg : 0 < g)
    (hu : 0 < a*p+b*q) (w : ℝ) (hw : 0 ≤ w) :
    (a*p+b*q)^2 * (w / (a*f+b*g)^2) ≤
      a*p/(a*p+b*q)*(p^2*(w/f^2)) + b*q/(a*p+b*q)*(q^2*(w/g^2)) := by
  have h₁ : 0 ≤ a*p/(a*p+b*q) := by positivity
  have h₂ : 0 ≤ b*q/(a*p+b*q) := by positivity
  have hs : a*p/(a*p+b*q)+b*q/(a*p+b*q)=1 := by
    rw [← add_div, div_self hu.ne']
  have hc := (convexOn_zpow (𝕜:=ℝ) (-2)).2 (show 0 < f/p by positivity)
    (show 0 < g/q by positivity) h₁ h₂ hs
  simp only [smul_eq_mul] at hc
  rw [show a*p/(a*p+b*q)*(f/p)+b*q/(a*p+b*q)*(g/q) =
      (a*f+b*g)/(a*p+b*q) by field_simp] at hc
  simp only [zpow_neg, zpow_ofNat, div_pow, inv_div] at hc
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left hc hw) _)
  · apply le_of_eq; ring
  · apply le_of_eq; ring


private def fee (A B C p f g h i j k l : ℝ) : ℝ :=
  p^2 * (A/f^2 + 3/g^2 + B/h^2 + 3/i^2 + 3/j^2 + 1/k^2 + C/l^2)

private def test (A B C p f g h i j k l : ℝ) : Prop :=
  0 < p ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
  fee A B C p f g h i j k l ≤ 1

set_option maxHeartbeats 1000000 in
private theorem combine {A B C a b t p f g h i j k l q F G H I J K L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (hu : t ≤ a*p+b*q)
    (hl : test A B C p f g h i j k l) (hr : test A B C q F G H I J K L) :
    fee A B C t (a*f+b*F) (a*g+b*G) (a*h+b*H) (a*i+b*I) (a*j+b*J) (a*k+b*K) (a*l+b*L) ≤ 1 := by
  rcases hl with ⟨hp,hf,hg,hh,hi,hj,hk,hj₁,hl⟩
  rcases hr with ⟨hq,hF,hG,hH,hI,hJ,hK,hJ₁,hr⟩
  have hw := ht.trans_le hu
  have he : a*p/(a*p+b*q)+b*q/(a*p+b*q)=1 := by
    rw [← add_div, div_self hw.ne']
  have h₀ := add_le_add
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ a*p/(a*p+b*q) by positivity))
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ b*q/(a*p+b*q) by positivity))
  simp only [mul_one,he] at h₀
  unfold fee at *
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hu 2)
    (by positivity)).trans ?_
  simp only [mul_add] at h₀ ⊢
  linarith only [h₀, blend ha hb hp hq hf hF hw A hA,
    blend ha hb hp hq hg hG hw 3 (by norm_num), blend ha hb hp hq hh hH hw B hB,
    blend ha hb hp hq hi hI hw 3 (by norm_num), blend ha hb hp hq hj hJ hw 3 (by norm_num),
    blend ha hb hp hq hk hK hw 1 (by norm_num), blend ha hb hp hq hj₁ hJ₁ hw C hC]

private def cert (u v : ℝ) (f g h i j : ℕ) : Prop :=
  test 3 3 0 (top u v) (line f (2*u-v) (3*v)) (line g (4*u-v) (3*v))
    (line h (8*u-v) (3*v)) (line i (16*u-v) (3*v)) (line j (32*u-v) (3*v))
    (32*81660*u) u

private def good (x : ℝ) (f g h i j : ℕ) : Prop :=
  fee 3 3 0 (top x 1) (line f (2*x-1) 3) (line g (4*x-1) 3)
    (line h (8*x-1) 3) (line i (16*x-1) 3) (line j (32*x-1) 3)
    (32*81660*x) x ≤ 1

private theorem interpolate {x u v U V a b : ℝ} {f g h i j : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x = a*u+b*U) (hy : 1 = a*v+b*V)
    (hl : cert u v f g h i j) (hr : cert U V f g h i j) : good x f g h i j := by
  have ht : 0 < top x 1 := (show 0 < line 0 x 1 by norm_num [line]).trans_le (le_top _ _ _)
  have hu := top_add u v U V ha hb
  rw [← hx,← hy] at hu
  have hz (e : ℝ) (z : ℕ) : line z (e*x-1) 3 =
      a*line z (e*u-v) (3*v) + b*line z (e*U-V) (3*V) := by
    rw [← line_add]
    congr 1
    · rw [hx,hy]; ring
    · linarith only [hy]
  have hk : 32*81660*x = a*(32*81660*u)+b*(32*81660*U) := by rw [hx]; ring
  unfold good
  rw [hz,hz,hz,hz,hz,hk]
  conv_lhs => arg 11; rw [hx]
  exact combine (by norm_num) (by norm_num) (by norm_num) ha hb ht hu hl hr

private theorem interval {x u U : ℝ} {f g h i j : ℕ}
    (hx : u ≤ x) (hy : x ≤ U) (hu : u < U)
    (hl : cert u 1 f g h i j) (hr : cert U 1 f g h i j) :
    ∃ f g h i j : ℕ, good x f g h i j := by
  have hp := sub_pos.mpr hu
  refine ⟨_,_,_,_,_,interpolate
    (div_nonneg (sub_nonneg.mpr hy) hp.le) (div_nonneg (sub_nonneg.mpr hx) hp.le)
      ?_ ?_ hl hr⟩
  · field_simp; ring
  · field_simp; ring

private theorem ray {x u : ℝ} {f g h i j : ℕ}
    (hx : u ≤ x) (hl : cert u 1 f g h i j) (hr : cert 1 0 f g h i j) :
    ∃ f g h i j : ℕ, good x f g h i j := by
  refine ⟨_,_,_,_,_,interpolate (a:=1) (by norm_num) (sub_nonneg.mpr hx) ?_ ?_ hl hr⟩ <;> ring

private def localCert (u v : ℝ) (g h i j : ℕ) : Prop :=
  test (1/3) 9 (3/64) (top u v) (200000*v) (line g (4*u-v) (3*v))
    (line h (32*u-7*v) (9*v)) (line i (16*u-v) (3*v)) (line j (32*u-v) (3*v))
    (32*81660*u) (81660*(8*u-v))

private def localGood (x : ℝ) (g h i j : ℕ) : Prop :=
  fee (1/3) 9 (3/64) (top x 1) 200000 (line g (4*x-1) 3)
    (line h (32*x-7) 9) (line i (16*x-1) 3) (line j (32*x-1) 3)
    (32*81660*x) (81660*(8*x-1)) ≤ 1

private theorem localInterp {x u v U V a b : ℝ} {g h i j : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x = a*u+b*U) (hy : 1 = a*v+b*V)
    (hl : localCert u v g h i j) (hr : localCert U V g h i j) : localGood x g h i j := by
  have ht : 0 < top x 1 := (show 0 < line 0 x 1 by norm_num [line]).trans_le (le_top _ _ _)
  have hu := top_add u v U V ha hb
  rw [← hx,← hy] at hu
  have hz (e : ℝ) (z : ℕ) : line z (e*x-1) 3 =
      a*line z (e*u-v) (3*v) + b*line z (e*U-V) (3*V) := by
    rw [← line_add]
    congr 1
    · rw [hx,hy]; ring
    · linarith only [hy]
  have hk : 32*81660*x = a*(32*81660*u)+b*(32*81660*U) := by rw [hx]; ring
  unfold localGood
  have ht₁ : (200000:ℝ) = a*(200000*v)+b*(200000*V) := by linarith only [hy]
  have ht₂ : line h (32*x-7) 9 =
      a*line h (32*u-7*v) (9*v) + b*line h (32*U-7*V) (9*V) := by
    rw [← line_add]
    congr 1
    · rw [hx]; linarith only [hy]
    · linarith only [hy]
  have ht₃ : 81660*(8*x-1) = a*(81660*(8*u-v))+b*(81660*(8*U-V)) := by
    rw [hx]; linarith only [hy]
  rw [hz,hz,hz,hk,ht₁,ht₂,ht₃]
  exact combine (by norm_num) (by norm_num) (by norm_num) ha hb ht hu hl hr

private theorem localInterval {x u U : ℝ} {g h i j : ℕ}
    (hx : u ≤ x) (hy : x ≤ U) (hu : u < U)
    (hl : localCert u 1 g h i j) (hr : localCert U 1 g h i j) :
    ∃ g h i j : ℕ, localGood x g h i j := by
  have hp := sub_pos.mpr hu
  refine ⟨_,_,_,_,localInterp
    (div_nonneg (sub_nonneg.mpr hy) hp.le) (div_nonneg (sub_nonneg.mpr hx) hp.le)
      ?_ ?_ hl hr⟩
  · field_simp; ring
  · field_simp; ring

private theorem c0_0 : localCert (1/2) 1 0 1 2 4 := by
  norm_num [localCert,test,fee,top,line]

private theorem c0_1 : localCert (27/32) 1 0 1 2 4 := by
  norm_num [localCert,test,fee,top,line]

private theorem c1_0 : localCert (27/32) 1 2 4 5 6 := by
  norm_num [localCert,test,fee,top,line]

private theorem c1_1 : localCert (8/5) 1 2 4 5 6 := by
  norm_num [localCert,test,fee,top,line]

private theorem c2_0 : cert (8/5) 1 1 2 3 5 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c2_1 : cert (43/16) 1 1 2 3 5 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c3_0 : cert (43/16) 1 1 3 4 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c3_1 : cert (29/10) 1 1 3 4 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c4_0 : cert (29/10) 1 2 3 5 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c4_1 : cert (145/32) 1 2 3 5 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c5_0 : cert (145/32) 1 2 4 5 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c5_1 : cert (97/20) 1 2 4 5 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c6_0 : cert (97/20) 1 3 4 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c6_1 : cert (237/32) 1 3 4 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c7_0 : cert (237/32) 1 3 5 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c7_1 : cert (8) 1 3 5 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c8_0 : cert (8) 1 4 6 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c8_1 : cert (415/32) 1 4 6 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c9_0 : cert (415/32) 1 5 6 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c9_1 : cert (23) 1 5 6 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c10_0 : cert (23) 1 6 6 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem c10_1 : cert 1 0 6 6 6 6 6 := by
  norm_num [cert,test,fee,top,line]

private theorem lowWitness {x : ℝ} (hx : 1/2 ≤ x) (hu : x ≤ 8/5) :
    ∃ g h i j : ℕ, localGood x g h i j := by
  rcases le_total x (27/32) with h|h
  · exact localInterval hx h (by norm_num) c0_0 c0_1
  exact localInterval h hu (by norm_num) c1_0 c1_1

private theorem witness {x : ℝ} (hx : 8/5 ≤ x) :
    ∃ f g h i j : ℕ, good x f g h i j := by
  rcases le_total x (43/16) with h|hh
  · exact interval hx h (by norm_num) c2_0 c2_1
  have hx := hh
  rcases le_total x (29/10) with h|hh
  · exact interval hx h (by norm_num) c3_0 c3_1
  have hx := hh
  rcases le_total x (145/32) with h|hh
  · exact interval hx h (by norm_num) c4_0 c4_1
  have hx := hh
  rcases le_total x (97/20) with h|hh
  · exact interval hx h (by norm_num) c5_0 c5_1
  have hx := hh
  rcases le_total x (237/32) with h|hh
  · exact interval hx h (by norm_num) c6_0 c6_1
  have hx := hh
  rcases le_total x (8) with h|hh
  · exact interval hx h (by norm_num) c7_0 c7_1
  have hx := hh
  rcases le_total x (415/32) with h|hh
  · exact interval hx h (by norm_num) c8_0 c8_1
  have hx := hh
  rcases le_total x (23) with h|hh
  · exact interval hx h (by norm_num) c9_0 c9_1
  have hx := hh
  exact ray hx c10_0 c10_1

private def factor : ℝ := (2/3)*200000^2
private def cost (x : ℝ) : ℝ := factor / (top x 1)^2

private theorem pos_factor : 0 < factor := by norm_num [factor]

private theorem pos_top (x : ℝ) : 0 < top x 1 :=
  (show 0 < line 0 x 1 by norm_num [line]).trans_le (le_top _ _ _)

private theorem low {x : ℝ} (hx : x ≤ 1/2) : cost x = 2/3 := by
  have h : top x 1 = 200000 := by
    refine le_antisymm ?_ ((show 200000 ≤ line 0 x 1 by norm_num [line]).trans (le_top _ _ _))
    unfold top
    simp only [max_le_iff, line]
    constructor
    · norm_num
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  norm_num [cost,h,factor]

private theorem cost_step {x : ℝ} (hx : 1/2 < x) {e : ℕ} (he : 1 ≤ e) (i : ℕ) :
    cost (child x e)/3 ≤ factor * (3 / line i (2^e*x-1) 3 ^ 2) := by
  have hp : 2 ≤ (2:ℝ)^e := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  have hu : 0 < (2:ℝ)^e*x-1 := by
    nlinarith
  have hv := lt_line i hu (show (0:ℝ)<3 by norm_num)
  have h : line i (2^e*x-1) 3 = 3 * line i (child x e) 1 := by
    unfold child
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp only [line]; ring
  have hw : line i (2^e*x-1) 3 ≤ 3 * top (child x e) 1 := by
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_top _ _ _) (by norm_num)
  unfold cost
  rw [show factor / top (child x e) 1 ^ 2 / 3 =
    factor * (3 / (3 * top (child x e) 1)^2) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_left₀ hv.le hw _)) pos_factor.le

private theorem geometric {x : ℝ} (hx : 1/2 < x) (n m : ℕ) :
    ∑ i ∈ range m, cost (child x (n+i+1))/3 ≤
      factor * (1 / ((2:ℝ)^n*81660*x)^2) := by
  have hf := pos_factor
  have hp : 0 < x := by linarith
  induction m generalizing n with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ m ih =>
    rw [sum_range_succ',Nat.add_zero]
    have ht : ∑ i ∈ range m, cost (child x (n+(i+1)+1))/3 ≤
        factor * (1 / ((2:ℝ)^(n+1)*81660*x)^2) := by
      simpa only [show ∀ i, n+(i+1)+1 = n+1+i+1 from fun i => by omega] using ih (n+1)
    have hs : cost (child x (n+1))/3 ≤
        factor * (3 / ((2:ℝ)^(n+1)*81660*x)^2) := by
      apply (cost_step hx (Nat.succ_pos n) 6).trans
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)) hf.le
      simp only [line]
      change 2^(n+1)*81660*x ≤ 81660*(2^(n+1)*x-1)+127123*3
      linarith
    apply (add_le_add ht hs).trans
    rw [pow_succ']
    apply le_of_eq
    ring

set_option maxHeartbeats 700000 in
private theorem cost_scalar {x : ℝ} (hx : 8/5 ≤ x) (m : ℕ) :
    ∑ i ∈ range m, cost (child x (i+1))/3 ≤ cost x := by
  obtain ⟨f,g,h,i,j,hg⟩ := witness hx
  unfold good fee at hg
  simp only [zero_div,add_zero] at hg
  have hv : 1/2 < x := by linarith
  have h₁ := cost_step hv (le_refl 1) f
  have h₂ := cost_step hv (show 1 ≤ 2 by decide) g
  have h₃ := cost_step hv (show 1 ≤ 3 by decide) h
  have h₄ := cost_step hv (show 1 ≤ 4 by decide) i
  have h₅ := cost_step hv (show 1 ≤ 5 by decide) j
  have h₆ := geometric hv 5 m
  have hs := add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆
  norm_num only [Nat.reduceAdd, pow_one, Nat.reducePow,
    show (2:ℝ)^2=4 by norm_num, show (2:ℝ)^3=8 by norm_num,
    show (2:ℝ)^4=16 by norm_num, show (2:ℝ)^5=32 by norm_num] at hs
  have hp := pos_top x
  have hf := pos_factor
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left m 5))
    (fun _ _ _ => (by unfold cost; positivity))) ?_
  rw [sum_range_add]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.reduceAdd]
  apply hs.trans
  simp only [← mul_add]
  rw [cost, div_eq_mul_one_div factor]
  apply mul_le_mul_of_nonneg_left _ hf.le
  norm_num only [show (32:ℝ)*81660=2613120 by norm_num] at hg
  exact (le_div_iff₀' (by positivity)).mpr hg



private theorem combined_step {x : ℝ} (hx : 1/2 < x) (i : ℕ) :
    cost (child (child x 3) 2)/9 ≤
      factor * (9 / line i (32*x-7) 9 ^ 2) := by
  have hu : 0 < 32*x-7 := by linarith
  have hv := lt_line i hu (show (0:ℝ)<9 by norm_num)
  have h : line i (32*x-7) 9 = 9 * line i (child (child x 3) 2) 1 := by
    unfold child
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp only [line]; ring
  have hw : line i (32*x-7) 9 ≤ 9 * top (child (child x 3) 2) 1 := by
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_top _ _ _) (by norm_num)
  unfold cost
  rw [show factor / top (child (child x 3) 2) 1 ^ 2 / 9 =
    factor * (9 / (9 * top (child (child x 3) 2) 1)^2) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_left₀ hv.le hw _)) pos_factor.le

private theorem overlap_tail {x : ℝ} (hx : 1/2 < x) (m : ℕ) :
    (∑ i ∈ range m, cost (child (child x 3) (i+4))/3) / 3 ≤
        factor * (3/64 / (81660*(8*x-1))^2) := by
  have hl : 1/2 < child x 3 := by unfold child; norm_num; linarith
  have hc : (∑ i ∈ range m, cost (child (child x 3) (i+4))/3) ≤
      factor * (1 / ((2:ℝ)^3*81660*child x 3)^2) := by
    simpa only [show ∀ i : ℕ, 3+i+1=i+4 from fun i => by omega] using geometric hl 3 m
  apply (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [show (2:ℝ)^3*81660*child x 3 = (8/3)*(81660*(8*x-1)) by unfold child; ring]
  rw [mul_pow]
  have h : 0 < 8*x-1 := by linarith
  apply le_of_eq
  field_simp
  ring

set_option maxHeartbeats 700000 in
private theorem overlap_scalar {x : ℝ} (hx : 1/2 < x) (hu : x ≤ 8/5) (m : ℕ) :
    2/9 + cost (child x 2)/3 + cost (child (child x 3) 2)/9 +
      (∑ i ∈ range m, cost (child x (i+4))/3) +
      (∑ i ∈ range m, cost (child (child x 3) (i+4))/3)/3 ≤ cost x := by
  obtain ⟨g,h,i,j,hg⟩ := lowWitness hx.le hu
  unfold localGood fee at hg
  have h₁ : (2:ℝ)/9 ≤ factor * (1/3 / 200000^2) := by norm_num [factor]
  have h₂ := cost_step hx (show 1 ≤ 2 by decide) g
  have h₃ := combined_step hx h
  have h₄ := cost_step hx (show 1 ≤ 4 by decide) i
  have h₅ := cost_step hx (show 1 ≤ 5 by decide) j
  have h₆ := geometric hx 5 m
  have h₇ := overlap_tail hx m
  have hs := add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆) h₇
  norm_num only [Nat.reduceAdd, pow_one, Nat.reducePow,
    show (2:ℝ)^2=4 by norm_num,
    show (2:ℝ)^4=16 by norm_num, show (2:ℝ)^5=32 by norm_num] at hs
  have hp := pos_top x
  have hf := pos_factor
  have ht := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left m 2))
    (f:=fun i => cost (child x (i+4))/3) (fun _ _ _ => (by unfold cost; positivity))
  rw [sum_range_add] at ht
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.reduceAdd,
    show ∀ i : ℕ, 2+i+4=5+i+1 from fun i => by omega] at ht
  refine le_trans
    (add_le_add (add_le_add (le_refl _) ht) (le_refl _)) ?_
  rw [← add_assoc, ← add_assoc]
  apply hs.trans
  simp only [← mul_add]
  rw [cost, div_eq_mul_one_div factor]
  apply mul_le_mul_of_nonneg_left _ hf.le
  norm_num only [show (32:ℝ)*81660=2613120 by norm_num] at hg
  exact (le_div_iff₀' (by positivity)).mpr hg


private theorem child_nonneg {x : ℝ} (hx : 1/2 < x) {e : ℕ} (he : 1 ≤ e) :
    0 ≤ child x e := by
  have hh : 2 ≤ (2:ℝ)^e := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  unfold child
  nlinarith

private def Valid (a : ℕ) :=
  ∀ {x : ℝ}, 0 ≤ x → ((roots a x).card : ℝ) ≤ 3^a * cost x

private theorem high {a : ℕ} (ih : Valid a) {x : ℝ} (h : 8/5 ≤ x) :
    ((roots (a+1) x).card : ℝ) ≤ 3^(a+1) * cost x := by
  obtain ⟨m,hm⟩ := count_step (show 0 ≤ x by linarith) a
  apply (Nat.cast_le.mpr hm).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range m, (3:ℝ)^a * cost (child x (i+1)) :=
      sum_le_sum (fun i _ => ih (child_nonneg (by linarith) (by omega)))
    _ = (3:ℝ)^(a+1) * (∑ i ∈ range m, cost (child x (i+1))/3) := by
      rw [pow_succ,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cost_scalar h m) (by positivity)

private theorem validSum {a : ℕ} (ih : Valid a) {x : ℝ} (h : 1/2 < x) (m : ℕ) :
    ∑ i ∈ range m, ((roots a (child x (i+4))).card : ℝ) ≤
      3^(a+1) * (∑ i ∈ range m, cost (child x (i+4))/3) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply (ih (child_nonneg h (show 1 ≤ i+4 by omega))).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

private theorem medium {a : ℕ} (ih : Valid a) (ih₁ : Valid (a+1))
    {x : ℝ} (hx : 1/2 < x) (hu : x ≤ 8/5) :
    ((roots (a+2) x).card : ℝ) ≤ 3^(a+2) * cost x := by
  have hy : 1/2 < child x 3 := by unfold child; norm_num; linarith
  obtain ⟨m,hm⟩ := count_overlap hx.le a
  apply (Nat.cast_le.mpr hm).trans
  push_cast
  have hc := child_nonneg hx (show 1 ≤ 2 by decide)
  have hd := child_nonneg hy (show 1 ≤ 2 by decide)
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    le_rfl (ih₁ hc)) (ih hd)) (validSum ih₁ hx m)) (validSum ih hy m)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (overlap_scalar hx hu m)
    (by positivity : (0:ℝ) ≤ 3^(a+2)))
  rw [pow_succ,pow_succ]
  exact le_of_eq (by ring)

private theorem bound (a : ℕ) : Valid a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x hx
    have hf := pos_factor
    have hc : 0 ≤ cost x := by unfold cost; positivity
    cases a with
    | zero =>
      have hh : roots 0 x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        cases (mem_roots.mp hy).2 with
        | nil hn => exact hx.not_gt hn
      rw [hh,card_empty,Nat.cast_zero]
      positivity
    | succ b =>
      rcases le_or_gt x (1/2) with h|h
      · have hu : roots (b+1) x ⊆ Carry.unitResidues b := by
          intro y hy
          obtain ⟨hl,hh⟩ := mem_roots.mp hy
          exact mem_filter.mpr ⟨mem_range.mpr hl,hh.unit hx⟩
        apply (Nat.cast_le.mpr (card_le_card hu)).trans
        rw [Carry.unitResidues_card,low h,pow_succ]
        push_cast
        exact le_of_eq (by ring)
      rcases le_total (8/5) x with hu|hu
      · exact high (ih b (by omega)) hu
      cases b with
      | zero =>
        have hh : roots 1 x = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          cases (mem_roots.mp hy).2 with
          | nil hn => exact hx.not_gt hn
          | step he _ hz =>
            cases hz with
            | nil hn => exact (child_nonneg h he).not_gt hn
        rw [hh,card_empty,Nat.cast_zero]
        positivity
      | succ c => exact medium (ih c (by omega)) (ih (c+1) (by omega)) h hu

private theorem last_line (x : ℝ) (hx : 0 ≤ x) :
    cost x ≤ 4/(x+3/2)^2 := by
  have hl : 81660*(x+3/2) ≤ top x 1 := by
    apply le_trans _ (le_top 6 _ _)
    simp only [line]
    linarith
  unfold cost
  apply (div_le_div_of_nonneg_left pos_factor.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hl 2)).trans
  rw [mul_pow, show factor / (81660^2 * (x + 3/2)^2) =
    (factor / 81660^2) / (x+3/2)^2 by field_simp]
  exact div_le_div_of_nonneg_right (by norm_num [factor]) (by positivity)

end

end Strong

/-- Inverse-offset probability after accounting for the overlap of gaps one and three. -/
theorem roots_strong (a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((roots a x).card : ℝ) ≤ 3^a * (4 / (x + 3 / 2)^2) :=
  (Strong.bound a hx).trans (mul_le_mul_of_nonneg_left
    (Strong.last_line x hx) (by positivity))

end Collatz.Cut.Tail
