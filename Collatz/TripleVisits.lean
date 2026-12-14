import Collatz.TripleArea

/-!
# Paying for the change of area at a tie

Multiply the three visit scores by the width plus a constant.
In the absence of ties the width has constant mean. Correlation
with its change is bounded by the drop of the visit scores.
-/
namespace Collatz

def swingFactor (J : Nat) := 2*(visitFactor J*100000000)+1
def visitBase (J : Nat) := 972800+1000000*(J*2^J)
def nearFactor := 20^6*100000000

theorem Offset.swing (s : Offset) {H J : Nat} (hb : s.gap<H)
    (hj : MergerBudget J) (hn : s≠merged) :
    s.left.visits H J ≤ s.right.visits H J + swingFactor J*s.drop H J ∧
    s.right.visits H J ≤ s.left.visits H J + swingFactor J*s.drop H J := by
  have := s.drop_eq hb hj hn
  have := s.visits_swing hb hj hn
  rw [swingFactor,Nat.add_mul,Nat.mul_assoc 2]
  omega

theorem Offset.near_drop (s : Offset) {H J : Nat} (hb : s.gap<H)
    (hj : MergerBudget J) (hn : s≠merged) (hs : s.gap≤6) :
    20^H ≤ nearFactor*s.drop H J := by
  have h := Nat.le_mul_of_pos_right (weight H s.gap)
    (by unfold load; omega : 0<s.load)
  rw [nearFactor,Nat.mul_assoc]
  exact Nat.le_trans (weight_near (Nat.le_of_lt hb) hs)
    (Nat.mul_le_mul_left _ (Nat.le_trans h (s.load_drop hb hj hn)))

noncomputable def Trio.visits (H J : Nat) (u : Trio) := u.sum (Offset.visits H J)
noncomputable def Trio.drop (H J : Nat) (u : Trio) := u.sum (Offset.drop H J)

theorem Trio.drop_eq {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) :
    (u.next 0).visits H J + (u.next 1).visits H J + u.drop H J = 2*u.visits H J := by
  have := u.a.drop_eq hb.1 hj hn.1
  have := u.b.drop_eq hb.2.1 hj hn.2.1
  have := u.c.drop_eq hb.2.2 hj hn.2.2
  unfold visits drop
  rw [u.sum_next]
  simp only [sum]
  omega

theorem Trio.near_drop {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) (hs : u.Near) :
    20^H ≤ nearFactor*u.drop H J := by
  unfold drop sum
  rw [Nat.mul_add,Nat.mul_add]
  rcases hs with h|h|h
  · have := u.a.near_drop hb.1 hj hn.1 h; omega
  · have := u.b.near_drop hb.2.1 hj hn.2.1 h; omega
  · have := u.c.near_drop hb.2.2 hj hn.2.2 h; omega

theorem Trio.tie_drop {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) (hs : u.Tied) :
    50*20^H ≤ u.drop H J := by
  have hh : 0<H := Nat.lt_of_le_of_lt (Nat.zero_le _) hb.1
  unfold drop sum
  rcases hs with h|h|h
  · have := u.a.drop_zero hh hj hn.1 h; omega
  · have := u.b.drop_zero hh hj hn.2.1 h; omega
  · have := u.c.drop_zero hh hj hn.2.2 h; omega

theorem Trio.visits_control {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) :
    u.visits H J ≤ 100000000*u.drop H J + 3*(visitBase J*20^H) := by
  have := u.a.visits_control hb.1 hj hn.1
  have := u.b.visits_control hb.2.1 hj hn.2.1
  have := u.c.visits_control hb.2.2 hj hn.2.2
  unfold visits drop sum visitBase
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem Trio.swing {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) :
    (u.next 0).visits H J ≤ (u.next 1).visits H J + swingFactor J*u.drop H J ∧
    (u.next 1).visits H J ≤ (u.next 0).visits H J + swingFactor J*u.drop H J := by
  have one {s l r : Offset} (h : SplitPair s l r) (hk : s.gap<H) (he : s≠merged) :
      l.visits H J ≤ r.visits H J+swingFactor J*s.drop H J ∧
      r.visits H J ≤ l.visits H J+swingFactor J*s.drop H J := by
    have := s.swing hk hj he
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have := one u.split.1 hb.1 hn.1
  have := one u.split.2.1 hb.2.1 hn.2.1
  have := one u.split.2.2 hb.2.2 hn.2.2
  unfold visits drop sum
  rw [Nat.mul_add,Nat.mul_add]
  omega

private theorem correlated {a b d l r s : Nat} (he : a+b=2*d) (ha : a≤d+2) (hb : b≤d+2)
    (hl : l≤r+s) (hr : r≤l+s) : a*l+b*r ≤ d*(l+r)+2*s := by
  rcases Nat.le_total d a with h|h
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
    have hg := Nat.mul_le_mul_left i hl
    have hh := Nat.mul_le_mul_right s (show i≤2 by omega)
    have eq : a*l+b*r + i*r = d*(l+r) + i*l := by grind
    rw [Nat.mul_add] at hg
    omega
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
    have hg := Nat.mul_le_mul_left i hr
    have hh := Nat.mul_le_mul_right s (show i≤2 by omega)
    have eq : a*l+b*r + i*l = d*(l+r) + i*r := by grind
    rw [Nat.mul_add] at hg
    omega

def fluctuation (J : Nat) := 2*swingFactor J + 400000000 + 12*visitBase J

theorem Trio.correlation {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) :
    (u.next 0).width*(u.next 0).visits H J + (u.next 1).width*(u.next 1).visits H J ≤
      u.width*((u.next 0).visits H J+(u.next 1).visits H J) + fluctuation J*u.drop H J := by
  have := u.moves_eq
  have := u.width_change
  have ha : (u.next 0).width≤u.width+2 := by omega
  have hc : (u.next 1).width≤u.width+2 := by omega
  by_cases ht : u.Tied
  · have h := Nat.add_le_add (Nat.mul_le_mul_right ((u.next 0).visits H J) ha)
      (Nat.mul_le_mul_right ((u.next 1).visits H J) hc)
    rw [← Nat.mul_add,Nat.add_mul] at h
    have h₁ := drop_eq hb hj hn
    have h₂ := visits_control hb hj hn
    have hg := Nat.mul_le_mul_left (visitBase J)
      (show 20^H≤u.drop H J by have := tie_drop hb hj hn ht; omega)
    rw [fluctuation,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 12]
    omega
  · have hv := swing hb hj hn
    have hg := correlated (u.width_mean ht) ha hc hv.1 hv.2
    rw [fluctuation,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
    omega

end Collatz
