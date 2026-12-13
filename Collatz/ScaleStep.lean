import Collatz.ScaleTransfer

/-!
# A scale change with controlled loss

Write K = u^(2p). Starting at any Y ≥ 2^(32 K), choose the next
scale X ≥ 2^K Y. Under the logarithmic saving assumption the loss
relative to any fixed initial coloring grows by at most D/u as a
fraction of the common grid. D is independent of all three scales.
-/
namespace Collatz

def LossStep (P : Nat → Prop) (N u D Y X : Nat) : Prop :=
  u*(loss P N X*Y) ≤ u*(loss P N Y*X) + D*N*X*Y

def CanGrow (P : Nat → Prop) (p D M : Nat) : Prop :=
  ∀ u, M≤u → ∀ N Y, 0<N → 2^(32*u^(2*p))≤Y →
    ∃ X, Y*2^(u^(2*p))≤X ∧ LossStep P N u D Y X

theorem bit_room {k j : Nat} (hj : j≤9*k) :
    2^k*3^j ≤ 2^(16*k) := by
  calc
    _ ≤ 2^k*3^(9*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
    _ ≤ 2^k*2^(15*k) := by
      rw [Nat.pow_mul,Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← Nat.pow_add,show k+15*k=16*k by omega]

private theorem growth_bounds {v u Y X : Nat} (hv : u≤v) (hy : 2^(32*(v*v))≤Y)
    (hx : X=Y*2^(16*(v*v))/3^(8*(v*v)+u*v)) :
    3^(8*(v*v)+u*v)≤2^(16*(v*v)) ∧ Y*2^(v*v)≤X ∧
    2^(16*(v*v))≤X ∧ (2^(v*v)*2^(v*v))*2^(16*(v*v))≤X*3^(8*(v*v)-u*v) := by
  have h₀ := Nat.mul_le_mul_right v hv
  have hr := bit_room (show 8*(v*v)+u*v≤9*(v*v) by omega)
  have ha : Y*2^(v*v)≤X := by
    rw [hx,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  have hY : Y≤X := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) ha
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hr,ha,
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_trans hy hY),?_⟩
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.le_trans hy (Nat.le_trans hY (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))))

private theorem size_bounds {u p v : Nat} (hu : 4≤u) (hp : 4≤p) (he : v=u^p) :
    u≤v ∧ 4≤2^(v*v) ∧ u^(p+4)≤2^(v*v) ∧ u*u+12≤2^(v*v)*2^(v*v) := by
  have hv : u≤v := by
    rw [he]
    exact Nat.le_trans (by simp : u≤u^1)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hh := Nat.mul_le_mul hv hv
  have hg := Nat.mul_le_mul hu hu
  have hL : v*v≤2^(v*v) := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨hv,by omega,Nat.le_trans ?_ hL,?_⟩
  · rw [he,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have := Nat.mul_le_mul_right (2^(v*v)) (show 2≤2^(v*v) by omega)
    omega

theorem CopiedColor.growth {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {p : Nat} (hp : 4≤p) (he : LogSaving p E) : ∃ D M, CanGrow P p D M := by
  obtain ⟨C,M,hC⟩ := he
  obtain ⟨D,hD⟩ := switches_bound
  refine ⟨232+(D+48*(1+20*C)),M+4,?_⟩
  intro u hu N Y hn hy
  let v := u^p
  have hv : v=u^p := rfl
  have heq : u^(2*p)=v*v := by rw [Nat.mul_comm 2 p,Nat.pow_mul,Nat.pow_two,hv]
  rw [heq] at hy ⊢
  let X := Y*2^(16*(v*v))/3^(8*(v*v)+u*v)
  have hg := hC u (by omega)
  rw [heq] at hg
  obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := size_bounds (by omega : 4≤u) hp hv
  obtain ⟨ha,hX,hB,hL⟩ := growth_bounds (X := X) hv₁ hy rfl
  have hb := discard_bound (hc.copies.fault_bound hg hv₂ hv₃) (hD S hc.inv u (by omega))
    (by omega) hv₁ hv hv₄ ha hL hB
  have h := hc.compare hn (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hy) ha (X := X) rfl
  refine ⟨X,hX,Nat.le_trans (Nat.mul_le_mul_left _ h) ?_⟩
  rw [Nat.mul_add,← Nat.mul_assoc u (tally _ _ _)]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ hb)
  exact Nat.le_of_eq (by ac_rfl)

end Collatz
