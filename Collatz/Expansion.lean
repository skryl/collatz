import Collatz.Orientation

/-!
# A sharp boundary bound for the triples on units modulo three

Keep just the triples whose three vertices are coprime to three.
Every finite set S of the surviving vertices has at least 2|S|/5
different neighbors outside S. The certificate assigns each vertex
at most five units of weight to send along its own triple. The two
possible destinations are one and two steps forward.
-/

namespace Collatz

/-- Adjacency in the hypergraph induced on the units modulo three. -/
def CoreNeighbor (x y : Nat) : Prop :=
  x%3≠0 ∧ y%3≠0 ∧ ∃ z, z%3≠0 ∧ Triple x y z

/-- The second list covers the outer vertex boundary of the first.
It may contain repetitions or superfluous vertices. -/
def CoversBoundary (A : Nat → Nat → Prop) (xs ys : List Nat) : Prop :=
  ∀ x ∈ xs, ∀ y, A x y → y ∈ xs ∨ y ∈ ys

theorem CoreNeighbor.together {x y : Nat} (h : CoreNeighbor x y) : Together x y := by
  obtain ⟨_,_,z,_,ht⟩ := h
  exact ⟨z,ht⟩

theorem unit_step {x : Nat} (hx : x%3≠0) : step x%3≠0 := by
  unfold step
  split <;> omega

theorem core_step {x : Nat} (hx : x%3≠0) : CoreNeighbor (step x) x :=
  ⟨unit_step hx,hx,_,unit_step (unit_step hx),(triple_step (by omega : 0<x)).swap⟩

theorem core_two {x : Nat} (hx : x%3≠0) : CoreNeighbor (step (step x)) x :=
  ⟨unit_step (unit_step hx),hx,_,unit_step hx,(triple_step (by omega : 0<x)).rotate.rotate⟩

private def parents (x : Nat) : List Nat :=
  if x%18=4 ∨ x%18=16 then [2*x,x/3] else [2*x]

private theorem parents_spec {x y : Nat} (hx : x%3≠0) (h : y ∈ parents x) :
    y%3≠0 ∧ step y=x := by
  unfold parents at h
  split at h <;> simp at h <;> unfold step <;> split <;> omega

private theorem parents_distinct (x : Nat) : (parents x).Nodup := by
  unfold parents
  split <;> simp <;> omega

private theorem layer {xs : List Nat} (hn : xs.Nodup) (hu : ∀ x ∈ xs, x%3≠0) :
    (xs.flatMap parents).Nodup ∧ ∀ y ∈ xs.flatMap parents, y%3≠0 ∧ step y ∈ xs := by
  have mem (ls : List Nat) (h : ∀ x ∈ ls, x%3≠0) (y) (hy : y ∈ ls.flatMap parents) :
      y%3≠0 ∧ step y ∈ ls := by
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hy
    obtain ⟨hy,hp⟩ := parents_spec (h x hx) he
    exact ⟨hy,hp.symm ▸ hx⟩
  refine ⟨?_,mem xs hu⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hn
    have hh := fun z hz => hu z (List.mem_cons_of_mem x hz)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨parents_distinct x,ih h₂ hh,?_⟩
    rintro a ha b hb rfl
    have he := (parents_spec (hu x (by simp)) ha).2
    exact h₁ (he ▸ (mem xs hh a hb).2)

/-- Weight sent to the middle vertex of one's triple. -/
private def firstWeight (x : Nat) : Nat :=
  if x%18=14 ∨ x%54=16 ∨ x%54=52 then 1 else 0

/-- Weight sent to the last vertex of one's triple. -/
private def lastWeight (x : Nat) : Nat :=
  if x%54=8 ∨ x%54=16 ∨ x%54=52 then 4 else
    match x%18 with
    | 1 | 5 | 10 => 3
    | 7 | 13 | 14 => 2
    | 17 => 4
    | _ => 5

private def collectWeight (w : Nat → Nat) (x : Nat) : Nat :=
  ((parents x).map w).sum

private theorem collect_mod {w : Nat → Nat} {m : Nat}
    (hw : ∀ a b, a%m=b%m → w a=w b)
    {x y : Nat} (he : x%(3*m)=y%(3*m)) (hf : x%18=y%18) :
    collectWeight w x = collectWeight w y := by
  have eq : x%m=y%m := by
    have h : m ∣ 3*m := Nat.dvd_mul_left _ _
    rw [← Nat.mod_mod_of_dvd x h,← Nat.mod_mod_of_dvd y h,he]
  have hd : (2*x)%m=(2*y)%m := by rw [Nat.mul_mod,eq,← Nat.mul_mod]
  have ht : (x/3)%m=(y/3)%m := by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,he]
  simp only [collectWeight,parents,hf]
  split <;> simp [hw _ _ hd,hw _ _ ht]

private theorem weight_mod {x y : Nat} (he : x%54=y%54) :
    firstWeight x=firstWeight y ∧ lastWeight x=lastWeight y := by
  simp only [firstWeight,lastWeight,he,show x%18=y%18 by omega,and_self]

private theorem capacity (x : Nat) : firstWeight x + lastWeight x ≤ 5 := by
  have table : ∀ i : Fin 54, firstWeight i.val + lastWeight i.val ≤ 5 := by decide
  obtain ⟨h,g⟩ := weight_mod (Nat.mod_mod x 54).symm
  rw [h,g]
  exact table ⟨_,by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem balance {x : Nat} (hx : x%3≠0) :
    firstWeight x + lastWeight x + 2 ≤
      collectWeight firstWeight x + collectWeight (collectWeight lastWeight) x := by
  have table : ∀ i : Fin 162, i.val%3≠0 →
      firstWeight i.val + lastWeight i.val + 2 ≤
        collectWeight firstWeight i.val + collectWeight (collectWeight lastWeight) i.val := by
    decide
  have next (a b : Nat) (h : a%54=b%54) :
      collectWeight lastWeight a = collectWeight lastWeight b := by
    -- At a fork the odd predecessor is odd, where the last weight
    -- depends only on its class modulo eighteen.
    have hd := (weight_mod (x := 2*a) (y := 2*b) (by omega)).2
    simp only [collectWeight,parents,show a%18=b%18 by omega]
    split
    · have hh : lastWeight (a/3) = lastWeight (b/3) := by
        have aux (z : Nat) (hz : z%2=1) :
            lastWeight z = match z%18 with
            | 1 | 5 | 10 => 3
            | 7 | 13 | 14 => 2
            | 17 => 4
            | _ => 5 := by
          unfold lastWeight
          rw [ite_eq_right (by omega)]
        rw [aux _ (by omega),aux _ (by omega),show a/3%18=b/3%18 by omega]
      simp [hd,hh]
    · simp [hd]
  let r := x%162
  have e : x%162=r%162 := (Nat.mod_mod _ _).symm
  have e' : x%54=r%54 := by omega
  obtain ⟨a,b⟩ := weight_mod e'
  have f := collect_mod (m := 54) (w := firstWeight) (fun _ _ h => (weight_mod h).1) e (by omega)
  have l := collect_mod next e (by omega)
  rw [a,b,f,l]
  exact table ⟨r,by unfold r; omega⟩ (by change r%3≠0; omega)

private def total (w : Nat → Nat) (xs : List Nat) := (xs.map w).sum

private theorem total_append (w : Nat → Nat) (xs ys : List Nat) :
    total w (xs++ys)=total w xs + total w ys := by simp [total]

private theorem total_subset (w : Nat → Nat) {xs ys : List Nat}
    (hn : xs.Nodup) (h : xs ⊆ ys) : total w xs ≤ total w ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hn
    have hy := h (by simp : a ∈ a::xs)
    have sub : xs ⊆ ys.erase a := by
      intro b hb
      exact (List.mem_erase_of_ne (by rintro rfl; exact ha hb)).mpr
        (h (List.mem_cons_of_mem _ hb))
    unfold total
    rw [((List.perm_cons_erase hy).map w).sum_nat,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih hx sub) _

private theorem total_collect (w : Nat → Nat) (xs : List Nat) :
    total w (xs.flatMap parents) = total (collectWeight w) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons,total_append,ih]
    rfl

private theorem total_balance (xs : List Nat) (hu : ∀ x ∈ xs, x%3≠0) :
    total firstWeight xs + total lastWeight xs + 2*xs.length ≤
      total (collectWeight firstWeight) xs + total (collectWeight (collectWeight lastWeight)) xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have ha := ih (fun a h => hu a (List.mem_cons_of_mem _ h))
    have hb := balance (hu x (by simp))
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

private theorem total_capacity (xs : List Nat) :
    total firstWeight xs + total lastWeight xs ≤ 5*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have := capacity x
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

/-- Sharp vertex expansion in the hypergraph induced by the units.
Adjacency means sharing one of the retained unordered triples. -/
theorem core_expansion {xs ys : List Nat} (hn : xs.Nodup) (hu : ∀ x ∈ xs, x%3≠0)
    (hc : CoversBoundary CoreNeighbor xs ys) : 2*xs.length ≤ 5*ys.length := by
  obtain ⟨n₁,h₁⟩ := layer hn hu
  obtain ⟨n₂,h₂⟩ := layer n₁ (fun z hz => (h₁ z hz).1)
  have s₁ : xs.flatMap parents ⊆ xs++ys := by
    intro z hz
    obtain ⟨hu',h⟩ := h₁ z hz
    exact List.mem_append.mpr (hc _ h z (core_step hu'))
  have s₂ : (xs.flatMap parents).flatMap parents ⊆ xs++ys := by
    intro z hz
    obtain ⟨hu',h⟩ := h₂ z hz
    exact List.mem_append.mpr (hc _ (h₁ _ h).2 z (core_two hu'))
  have h := Nat.add_le_add (total_subset firstWeight n₁ s₁) (total_subset lastWeight n₂ s₂)
  rw [total_collect,total_collect,total_collect,total_append,total_append] at h
  have := total_balance xs hu
  have := total_capacity ys
  omega

end Collatz
