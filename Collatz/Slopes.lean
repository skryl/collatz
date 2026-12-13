import Collatz.Pairs

/-!
# Which pairs can synchronize at fixed times?

Two positive slopes can merge at a common time on a full subprogression
exactly when their ratio is an integral power of six. The general form
allows an arbitrary fixed difference between the two clocks.
-/

namespace Collatz

/-- Slopes whose ratio is 6^z for an integer z, written without division. -/
def Compatible (m n : Nat) : Prop := ∃ u v : Nat, 6^u*m = 6^v*n

theorem Compatible.refl (m : Nat) : Compatible m m := ⟨0,0,rfl⟩

theorem Compatible.mul {m n : Nat} (h : Compatible m n) (p : Nat) :
    Compatible (m*p) (n*p) := by
  obtain ⟨u,v,hu⟩ := h
  exact ⟨u,v,by rw [← Nat.mul_assoc, hu, Nat.mul_assoc]⟩

theorem Compatible.fuse {m n : Nat} (h : Compatible m n) (hm : 0 < m) (hn : 0 < n)
    (x y : Nat) : Fuse 0 0 x m y n := by
  obtain ⟨u,v,he⟩ := h
  rcases Nat.le_total u v with huv | hvu
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [Nat.pow_add, Nat.mul_assoc] at he
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) he
    rw [hh]
    exact fuse_six d x y n hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hvu
    rw [Nat.pow_add, Nat.mul_assoc] at he
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) he
    rw [← hh]
    exact (fuse_six d y x m hm).symm

/-- Two distinct matches in the same binary cylinder force the slope relation. -/
theorem compatible_of_repeat {x m y n i j r p : Nat} (hp : 0 < p)
    (h₀ : steps i (x+m*r) = steps j (y+n*r))
    (h₁ : steps i (x+m*(r+2^(i+j)*p)) = steps j (y+n*(r+2^(i+j)*p))) :
    Compatible (2^j*m) (2^i*n) := by
  obtain ⟨u,_,hu⟩ := steps_six i (x+m*r)
  obtain ⟨v,_,hv⟩ := steps_six j (y+n*r)
  rw [Nat.pow_add, show x+m*(r+2^i*2^j*p)=x+m*r+2^i*(2^j*m*p) by grind,
      show y+n*(r+2^i*2^j*p)=y+n*r+2^j*(2^i*n*p) by grind,
      hu, hv, h₀] at h₁
  refine ⟨u,v,Nat.mul_right_cancel hp ?_⟩
  rw [Nat.mul_assoc, Nat.mul_assoc (6^v)]
  exact Nat.add_left_cancel h₁

/-- Exact classification for two affine forms with fixed prior times a,b. -/
theorem fuse_iff_compatible (a b x y m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    Fuse a b x m y n ↔ Compatible (2^a*m) (2^b*n) := by
  constructor
  · rintro ⟨r,p,i,j,hp,hij,h⟩
    have h₀ := h 0
    rw [Nat.mul_zero, Nat.add_zero] at h₀
    have h₁ := h (2^(i+j))
    rw [Nat.mul_comm p] at h₁
    obtain ⟨u,v,huv⟩ := compatible_of_repeat hp h₀ h₁
    refine ⟨u,v,Nat.mul_left_cancel (Nat.two_pow_pos i) ?_⟩
    have he : 2^i*2^a = 2^b*2^j := by
      rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm i, hij]
    calc
      _ = 6^u*(2^i*2^a)*m := by ac_rfl
      _ = 2^b*(6^u*(2^j*m)) := by rw [he]; ac_rfl
      _ = _ := by rw [huv]; ac_rfl
  · rintro ⟨u,v,he⟩
    obtain ⟨c,_,hc⟩ := steps_six b x
    obtain ⟨d,_,hd⟩ := steps_six a y
    have h : Compatible (6^c*(2^a*m)) (6^d*(2^b*n)) := by
      refine ⟨d+u,c+v,?_⟩
      rw [Nat.pow_add, Nat.pow_add]
      calc
        _ = 6^d*6^c*(6^u*(2^a*m)) := by ac_rfl
        _ = _ := by rw [he]; ac_rfl
    have hm' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 6) (n := c))
      (Nat.mul_pos (Nat.two_pow_pos a) hm)
    have hn' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 6) (n := d))
      (Nat.mul_pos (Nat.two_pow_pos b) hn)
    apply (h.fuse hm' hn' (steps b x) (steps a y)).prepend (s := 0)
      (p := 2^(a+b)) (i := b) (j := a) (Nat.two_pow_pos _) (by omega)
    · intro k
      rw [Nat.zero_add, Nat.pow_add, show m*(2^a*2^b*k)=2^b*(2^a*m*k) by ac_rfl, hc,
        Nat.mul_assoc (6^c)]
    · intro k
      rw [Nat.zero_add, Nat.pow_add, show n*(2^a*2^b*k)=2^a*(2^b*n*k) by ac_rfl, hd,
        Nat.mul_assoc (6^d)]

theorem synchronous_iff_compatible (x y m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    Fuse 0 0 x m y n ↔ Compatible m n := by
  simpa only [Nat.pow_zero, Nat.one_mul] using fuse_iff_compatible 0 0 x y m n hm hn

end Collatz
