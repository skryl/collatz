import Collatz.Exits

/-!
# Ends of a three-node component

An end chooses a nested surviving component at each cutoff. Initial
segments exhaust all finite sets of vertices. Two ends lie in the same
basic neighborhood at level N when their choices there coincide.
-/
namespace Collatz

structure GraphEnd (x : Nat) where
  region : Nat → Nat → Prop
  level : ∀ N, ∃ a, N<a ∧ ∀ y, region N y ↔ Tail N a y
  nested : ∀ {N M y}, N ≤ M → region M y → region N y
  base : region 0 x

variable {x a b N M : Nat}

def Share (E F : GraphEnd x) (N : Nat) : Prop :=
  ∃ y, E.region N y ∧ F.region N y

/-- A basic neighborhood containing only one end. -/
def GraphEnd.Isolated (E : GraphEnd x) : Prop :=
  ∃ N, ∀ F, Share E F N → E=F

def GraphEnd.AllRich (E : GraphEnd x) : Prop :=
  ∀ N, ∃ y, E.region N y ∧ y%3≠0

theorem GraphEnd.choose_level (E : GraphEnd x) (N : Nat) : ∃ y, E.region N y := by
  obtain ⟨a,ha,H⟩ := E.level N
  exact ⟨a,(H a).mpr (.refl ha)⟩

theorem GraphEnd.above {E : GraphEnd x} (h : E.region N a) : N<a := by
  obtain ⟨_,_,H⟩ := E.level N
  exact ((H a).mp h).above.2

theorem GraphEnd.connected {E : GraphEnd x} (h : E.region N a) (g : E.region N b) :
    Tail N a b := by
  obtain ⟨_,_,H⟩ := E.level N
  exact ((H a).mp h).symm.trans ((H b).mp g)

theorem GraphEnd.move {E : GraphEnd x} (h : E.region N a) (g : Tail N a b) :
    E.region N b := by
  obtain ⟨_,_,H⟩ := E.level N
  exact (H b).mpr (((H a).mp h).trans g)

theorem GraphEnd.link {E : GraphEnd x} (h : E.region N a) : Linked x a :=
  (GraphEnd.connected E.base (E.nested (Nat.zero_le _) h)).linked

theorem Share.same {E F : GraphEnd x} (h : Share E F N) (y : Nat) :
    E.region N y ↔ F.region N y := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨fun g => GraphEnd.move hb (GraphEnd.connected ha g),
    fun g => GraphEnd.move ha (GraphEnd.connected hb g)⟩

theorem ends_equal {E F : GraphEnd x} (h : ∀ N, Share E F N) : E=F := by
  have he : E.region=F.region := funext fun n => funext fun y => propext ((h n).same y)
  cases E
  cases F
  congr

theorem Ray.join {r : Nat} (ha : Ray r a) (hb : Ray r b) (h₁ : N<a) (h₂ : N<b) :
    Tail N a b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have aux {s t : Nat} (h : s ≤ t) (hp : N<2^s*r) : Tail N (2^s*r) (2^t*r) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm s, Nat.pow_add,Nat.mul_assoc]
    exact tail_scale hp _
  rcases Nat.le_total i j with h|h
  · exact aux h h₁
  · exact (aux h h₂).symm

private theorem far_double (ha : 0<a) (N : Nat) : N<2^N*a :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ ha)

/-- The end following the infinite chain a,2a,4a,... away from x. -/
def doublingEnd (h : Linked x a) : GraphEnd x where
  region N y := Tail N (2^N*a) y
  level N := ⟨_,far_double h.pos.2 N,fun _ => Iff.rfl⟩
  nested := by
    intro N M y hle hy
    exact (Ray.join (r := a) ⟨N,rfl⟩ ⟨M,rfl⟩ (far_double h.pos.2 N)
      (Nat.lt_of_le_of_lt hle hy.above.1)).trans (hy.weaken hle)
  base := by simpa using tail_zero_iff.mpr h.symm

theorem doubling_mem (h : Linked x a) {y : Nat} (hy : N<y) (hr : Ray a y) :
    (doublingEnd h).region N y :=
  Ray.join ⟨N,rfl⟩ hr (far_double h.pos.2 N) hy

/-- A thin surviving component supports exactly one end. -/
theorem isolated_of_thin {E : GraphEnd x} (h : E.region N a) (ht : ¬ Rich N a) :
    E.Isolated := by
  obtain ⟨r,_,_,_,hr⟩ := thin_ray (GraphEnd.above h) ht
  refine ⟨N,?_⟩
  intro F hF
  apply ends_equal
  intro M
  obtain ⟨u,hu⟩ := E.choose_level (N+M)
  obtain ⟨v,hv⟩ := F.choose_level (N+M)
  have hr₁ := (hr u).mp (GraphEnd.connected h (E.nested (by omega) hu))
  have hr₂ := (hr v).mp (GraphEnd.connected ((hF.same _).mp h) (F.nested (by omega) hv))
  have h₁ := E.nested (show M ≤ N+M by omega) hu
  have h₂ := F.nested (show M ≤ N+M by omega) hv
  exact ⟨u,h₁,GraphEnd.move h₂ (hr₂.join hr₁ (GraphEnd.above h₂) (GraphEnd.above h₁))⟩

theorem doubling_isolated (h : Linked x a) (ha : a%3=0) : (doublingEnd h).Isolated := by
  have hg : Gate a a := ⟨Nat.le_refl _,by have := h.pos.2; omega⟩
  exact isolated_of_thin (doubling_mem h hg.2 ⟨1,rfl⟩) (fun e => (gate_rich_iff hg).mp e ha)

/-- Every basic neighborhood contains the end of an odd multiple of
three. In particular the isolated ends are dense. -/
theorem isolated_dense (E : GraphEnd x) (N : Nat) :
    ∃ a, a%2=1 ∧ a%3=0 ∧ ∃ h : Linked x a, Share E (doublingEnd h) N := by
  obtain ⟨u,hu⟩ := E.choose_level N
  by_cases h : Rich N u
  · obtain ⟨M,H⟩ := h.window 0 6 3 1 (by decide) (by decide)
    obtain ⟨k,_,ht⟩ := H M (Nat.le_refl _)
    have he := GraphEnd.move hu (ht 0 (by decide))
    exact ⟨_,by omega,by omega,GraphEnd.link he,_,he,
      doubling_mem _ (GraphEnd.above he) ⟨0,by simp⟩⟩
  · obtain ⟨r,hr,_,hm,_,ht⟩ := (thin_iff (GraphEnd.above hu)).mp h
    obtain ⟨j,b,hb⟩ := factor_two (by omega : 0<r)
    have hb' : (2*b+1)%3=0 := by
      apply Classical.byContradiction
      intro hne
      exact scale_unit hne j (hb ▸ hm)
    have he := GraphEnd.move hu ht
    have link : Linked x (2*b+1) :=
      (GraphEnd.link he).trans (by rw [hb]; exact (tail_scale (by omega : 0<2*b+1) j).linked.symm)
    exact ⟨2*b+1,by omega,hb',link,r,he,doubling_mem link hr ⟨j,hb⟩⟩

theorem isolated_end_iff (E : GraphEnd x) :
    E.Isolated ↔ ∃ a, a%2=1 ∧ a%3=0 ∧ ∃ h : Linked x a, E=doublingEnd h := by
  constructor
  · rintro ⟨N,H⟩
    obtain ⟨a,ho,hm,h,hs⟩ := isolated_dense E N
    exact ⟨a,ho,hm,h,H _ hs⟩
  · rintro ⟨_,_,hm,h,rfl⟩
    exact doubling_isolated h hm

theorem all_rich_iff (E : GraphEnd x) : E.AllRich ↔ ¬ E.Isolated := by
  constructor
  · intro H hi
    obtain ⟨a,_,hm,h,rfl⟩ := (isolated_end_iff E).mp hi
    obtain ⟨y,hy,hu⟩ := H a
    have hg : Gate a a := ⟨Nat.le_refl _,by have := h.pos.2; omega⟩
    have hh := GraphEnd.connected (doubling_mem h hg.2 ⟨1,rfl⟩) hy
    exact (gate_rich_iff hg).mp ⟨y,hh,hu⟩ hm
  · intro hn M
    obtain ⟨u,hu⟩ := E.choose_level M
    have hr : Rich M u := Classical.byContradiction fun ht => hn (isolated_of_thin hu ht)
    obtain ⟨a,ha,h3⟩ := hr
    exact ⟨a,GraphEnd.move hu ha,h3⟩

theorem isolated_root_unique (ha : Linked x a) (hb : Linked x b)
    (ho : a%2=1) (ho' : b%2=1) (hm : a%3=0) (he : doublingEnd ha = doublingEnd hb) :
    a=b := by
  have hg : Gate a a := ⟨Nat.le_refl _,by omega⟩
  have hu := doubling_mem ha hg.2 ⟨1,rfl⟩
  rw [he] at hu
  have ht : Tail a (2*a) (2^a*b) := Tail.symm hu
  obtain ⟨j,hj⟩ := (ray_iff hg.2 (by omega) (by rw [step_double]; exact Nat.le_refl _)).mp ht
  rw [← Nat.mul_assoc,← Nat.pow_succ] at hj
  exact odd_part ho ho' hj.symm

theorem unbounded_isolated (hx : 0<x) (K : Nat) :
    ∃ a, K<a ∧ a%2=1 ∧ a%3=0 ∧ ∃ h : Linked x a, (doublingEnd h).Isolated := by
  obtain ⟨k,hk,h⟩ := component_progression hx 6 3 K (by decide)
  exact ⟨3+6*k,by omega,by omega,by omega,h,doubling_isolated h (by omega)⟩

end Collatz
