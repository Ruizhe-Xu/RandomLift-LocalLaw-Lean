import RandomLift.Full.Propagation

/-!
# Interior incidence in a frozen chart

The original cross block and the type labels of the sites determine all
missing directed slots. The incidence formula is derived by partitioning
the neighbors of one interior vertex.
-/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace RandomLift.Green.Sites
open Blocks Boundary Sampling Local

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Site V N} (P : Sites κ ν ω s r x y)

def inside : SimpleGraph (Site V N) where
  Adj u v := u ∈ Set.range P.core ∧ v ∈ Set.range P.core ∧ (liftGraph ω).Adj u v
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := fun _ h => h.2.2.ne rfl

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem inside_core (i j : κ) :
    P.inside.Adj (P.core i) (P.core j) ↔ (liftGraph ω).Adj (P.core i) (P.core j) :=
  ⟨fun h => h.2.2,fun h => ⟨⟨i,rfl⟩,⟨j,rfl⟩,h⟩⟩

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem directed_label (q : Weight V) (j : Groups J) :
    siteWeight q r j = q (P.core (P.tail j)).1 (P.f (.inl (P.g (j,P.a)))).1 := by
  have ho : origin ω s r (j,P.a) = P.core (P.tail j) := by
    rw [P.origins,Function.comp_apply,(P.hv _ _ _).mpr ⟨rfl,rfl⟩]
    rfl
  have ht : Sampling.target ω s r (j,P.a) = P.f (.inl (P.g (j,P.a))) := by
    rw [P.targets]; rfl
  rw [← ho,← ht]
  simp only [siteWeight,origin,Sampling.target]
  split <;> rfl

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem exterior_sum (q : Weight V) (i : κ) :
    (∑ a : ν, adjacency ω (P.core i) (P.f (.inl a)) * q (P.core i).1 (P.f (.inl a)).1) =
      ∑ j ∈ P.slotsAt (P.core i), siteWeight q r j := by
  let terminal := P.g ∘ pick P.a (1 : Groups J → Equiv.Perm α)
  have h (a : ν) : adjacency ω (P.core i) (P.f (.inl a)) =
      (inc P.tail * (inc terminal)ᵀ) i a := by
    rw [core,P.boundary]
    exact congrArg (fun B => B i a) (cross_block P.hv (1 : Groups J → Equiv.Perm α)).2.1
  simp only [h, Matrix.mul_apply, Matrix.transpose_apply, inc_entry, Finset.sum_mul]
  rw [Finset.sum_comm,slotsAt,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : P.tail j = i
  · subst i
    rw [if_pos rfl,P.directed_label]
    simp [terminal,pick]
  · simp [Ne.symm he,P.core_inj.ne he]

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem inside_sum (q : Weight V) (i : κ) :
    (∑ a : κ, adjacency ω (P.core i) (P.core a) * q (P.core i).1 (P.core a).1) =
      ∑ a ∈ P.inside.neighborFinset (P.core i), q (P.core i).1 a.1 := by
  let g := fun a => P.inside.adjMatrix ℂ (P.core i) a * q (P.core i).1 a.1
  calc
    _ = ∑ a ∈ univ.image P.core, g a := by
      rw [sum_image P.core_inj.injOn]
      simp only [g,adjacency,adjMatrix_apply,P.inside_core]
    _ = ∑ a, g a := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      have h : ¬ P.inside.Adj (P.core i) j := fun hs =>
        hj (mem_image.mpr (by obtain ⟨a,ha⟩ := hs.2.1; exact ⟨a,mem_univ _,ha⟩))
      simp [g,adjMatrix_apply,h]
    _ = _ := by simp [g,adjMatrix_apply,neighborFinset_eq_filter,sum_filter,ite_mul]

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem incidence (q : Weight V) (hq : ∀ i j, ¬H.Adj i j → q i j = 0) (i : κ) :
    (∑ j ∈ P.slotsAt (P.core i), siteWeight q r j) +
      (∑ a ∈ P.inside.neighborFinset (P.core i), q (P.core i).1 a.1) =
      ∑ j, q (P.core i).1 j := by
  let g := fun a => adjacency ω (P.core i) a * q (P.core i).1 a.1
  calc
    _ = ∑ a ∈ univ.image P.f, g a := by
      rw [← P.inside_sum q,← P.exterior_sum q, sum_image P.inj.injOn,Fintype.sum_sum_type]
      rfl
    _ = ∑ a, g a := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hn : j ∉ Set.range P.f := fun ⟨a,ha⟩ => hj (mem_image.mpr ⟨a,mem_univ _,ha⟩)
      simp [g,core,adjacency,adjMatrix_apply,P.closed i j hn]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : H.Adj (P.core i).1 j
      · simp [g,adjacency,adjMatrix_apply,liftGraph_adj,h,ite_mul]
      · simp [g,hq _ _ h]

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem interior {R ℓ : ℕ}
    (hx : ∀ j, P.inside.Reachable x (P.core (P.tail j)) → ℓ ≤ P.inside.dist x (P.core (P.tail j)))
    (hy : ∀ j, P.inside.Reachable y (P.core (P.tail j)) → ℓ ≤ P.inside.dist y (P.core (P.tail j)))
    (hd : ∀ i j, P.inside.dist i j ≤ 4*R+1)
    (hc : P.inside.IsAcyclic ∨
      (∃ u v, P.inside.Adj u v ∧ (P.inside.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w t, P.inside.Adj u v ∧ P.inside.Adj w t ∧ ¬P.inside.Reachable u w ∧
        ((P.inside.deleteEdges {s(u,v)}).deleteEdges {s(w,t)}).IsAcyclic)) :
    P.Interior P.inside R ℓ :=
  ⟨fun _ _ h => h.2.2,P.inside_core,fun _ _ h => h.2.1,P.incidence,hx,hy,hd,hc⟩

end RandomLift.Green.Sites

