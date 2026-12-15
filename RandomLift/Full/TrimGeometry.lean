import RandomLift.Full.CollarReturn
import RandomLift.Full.EnclosedGeometry

/-!
# Orienting all trees attached to a core

Choose one root in each component of the core, and a shortest path toward
it at every noncore vertex. A bridge cannot point away from the root
at both of its endpoints. The reversed distance is a well-founded rank.
-/

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace RandomLift.Local
namespace Trim

variable {X : Type*} {G T : SimpleGraph X} {S : Set X}

private theorem first_step {i a : X} (hr : G.Reachable i a) (hne : i ≠ a) :
    ∃ k, G.Adj i k ∧ G.dist k a < G.dist i a ∧
      ∀ j, j ≠ k → (G.deleteEdges {s(i,j)}).Reachable i a := by
  obtain ⟨p,hp,hl⟩ := hr.exists_path_of_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons i k a h p =>
    refine ⟨k,h,?_,?_⟩
    · rw [← hl,Walk.length_cons]
      exact Nat.lt_succ_of_le (G.dist_le p)
    intro j hj
    apply reachable_delete_edges_iff_exists_walk.mpr
    refine ⟨.cons h p,?_⟩
    rw [Walk.edges_cons,List.mem_cons]
    rintro (he | he)
    · rcases Sym2.eq_iff.mp he with h' | h'
      · exact hj h'.2
      · exact h.ne h'.1
    · exact (Walk.cons_isPath_iff _ _).mp hp |>.2 (p.fst_mem_support_of_mem_edges he)

private theorem oriented [Fintype X]
    (inner : ∀ i j, T.Adj i j ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j)
    (touch : ∀ i j, G.Adj i j → ∃ a ∈ S, G.Reachable i a)
    (conn : ∀ a ∈ S, ∀ b ∈ S, G.Reachable a b → T.Reachable a b)
    (bridge : ∀ i j, i ∉ S → G.Adj i j → G.IsBridge s(i,j)) :
    ∃ parent : X → X, ∃ rank : X → ℕ,
      (∀ i j, i ∉ S → G.Adj i j → G.Adj i (parent i)) ∧
      ∀ i j, i ∉ S → G.Adj i j → j ≠ parent i →
        j ∉ S ∧ parent j = i ∧ rank j < rank i := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨id,fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr h =>
    let root : X → X := fun i => Classical.epsilon (fun a => a ∈ S ∧ G.Reachable i a)
    have root_adj {i j} (h : G.Adj i j) : root i = root j := by
      unfold root
      congr 1
      funext a
      exact propext (and_congr_right' ⟨fun h' => h.symm.reachable.trans h',
        fun h' => h.reachable.trans h'⟩)
    have rooted {i j} (h : G.Adj i j) : root i ∈ S ∧ G.Reachable i (root i) :=
      Classical.epsilon_spec (touch i j h)
    let depth := fun i => G.dist i (root i)
    have step (i) : ∃ k, ∀ j, i ∉ S → G.Adj i j →
        G.Adj i k ∧ depth k < depth i ∧ (j ≠ k → (G.deleteEdges {s(i,j)}).Reachable i (root i)) := by
      by_cases h : i ∉ S ∧ ∃ j, G.Adj i j
      · obtain ⟨hi,j,hj⟩ := h
        obtain ⟨k,hk,hd,hh⟩ := first_step (rooted hj).2
          (fun he => hi (he.symm ▸ (rooted hj).1))
        refine ⟨k,fun j _ _ => ⟨hk,?_,hh j⟩⟩
        unfold depth
        rwa [← root_adj hk]
      · exact ⟨i,fun j hi hj => (h ⟨hi,j,hj⟩).elim⟩
    choose parent hp using step
    refine ⟨parent,fun i => univ.sup depth - depth i,fun i j hi hij => (hp i j hi hij).1,?_⟩
    intro i j hi hij hne
    have hu := (hp i j hi hij).2.2 hne
    have hnot : ¬(G.deleteEdges {s(i,j)}).Reachable j (root i) := fun hv =>
      (isBridge_iff.mp (bridge i j hi hij)).2 (hu.trans hv.symm)
    have hj : j ∉ S := by
      intro hj
      have ht := conn j hj (root i) (rooted hij).1 (hij.symm.reachable.trans (rooted hij).2)
      have hle : T ≤ G.deleteEdges {s(i,j)} := by
        intro a b h
        obtain ⟨ha,hb,hab⟩ := (inner _ _).mp h
        refine deleteEdges_adj.mpr ⟨hab,?_⟩
        intro he
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h' | h'
        · exact hi (h'.1 ▸ ha)
        · exact hi (h'.2 ▸ hb)
      exact hnot (ht.some.mapLe hle).reachable
    have he : parent j = i := by
      by_contra h
      have ht := (hp j i hj hij.symm).2.2 (Ne.symm h)
      rw [Sym2.eq_swap, ← root_adj hij] at ht
      exact hnot ht
    refine ⟨hj,he,?_⟩
    have hd := (hp j i hj hij.symm).2.1
    rw [he] at hd
    have hle : depth j ≤ univ.sup depth := le_sup (f := depth) (mem_univ j)
    change univ.sup depth - depth j < univ.sup depth - depth i
    omega

theorem nonempty {V : Type} [Fintype V] {N : ℕ}
    {G T : SimpleGraph (Site V N)} {S : Set (Site V N)}
    (inner : ∀ i j, T.Adj i j ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j)
    (touch : ∀ i j, G.Adj i j → ∃ a ∈ S, G.Reachable i a)
    (conn : ∀ a ∈ S, ∀ b ∈ S, G.Reachable a b → T.Reachable a b)
    (bridge : ∀ i j, i ∉ S → G.Adj i j → G.IsBridge s(i,j)) :
    Nonempty (Trim G T S) := by
  obtain ⟨p,r,h₁,h₂⟩ := oriented inner touch conn bridge
  exact ⟨⟨p,r,inner,h₁,h₂⟩⟩

end Trim
end RandomLift.Local

namespace RandomLift
variable {X : Type*} {G T : SimpleGraph X} {U : Set X}

private theorem trace_step {K : SimpleGraph X} (h : ∀ i j, G.Adj i j → K.Reachable i j)
    {x y} (hx : G.Reachable x y) : K.Reachable x y := by
  obtain ⟨p⟩ := hx
  induction p with
  | nil => exact Reachable.rfl
  | cons e _ ih => exact (h _ _ e).trans ih

theorem skipped_bridge {x y : X} (h : AtMostOneCycle G)
    (hx : G.Adj x y) (ht : T ≤ G.deleteEdges {s(x,y)}) (hc : ¬T.IsAcyclic) :
    G.IsBridge s(x,y) := by
  classical
  obtain ⟨t,ht',ha⟩ := h
  by_cases hz : t.card = 0
  · rw [card_eq_zero.mp hz,coe_empty,deleteEdges_empty] at ha
    exact isAcyclic_iff_forall_adj_isBridge.mp ha hx
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
  rw [coe_singleton] at ha
  let K := G.deleteEdges {s(x,y)}
  let F := G.deleteEdges {e}
  have hf : F.IsAcyclic := ha
  have cycle : ∃ a, ∃ p : T.Walk a a, p.IsCycle ∧ e ∈ p.edges := by
    by_contra hn
    apply hc
    intro a p hp
    have hsub : T.deleteEdges {e} ≤ F :=
      deleteEdges_mono (ht.trans (deleteEdges_le _))
    have hedge (u : Sym2 X) (hu : u ∈ p.edges) : u ∉ ({e} : Set (Sym2 X)) :=
      fun he => hn ⟨a,p,hp,(Set.mem_singleton_iff.mp he) ▸ hu⟩
    exact hf ((p.toDeleteEdges {e} hedge).mapLe hsub)
      ((Walk.mapLe_isCycle hsub).mpr (hp.toDeleteEdges T {e} hedge))
  obtain ⟨a,p,hp,hmem⟩ := cycle
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu,hr⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨a,p,hp,hmem⟩
    have hne : s(x,y) ≠ s(u,v) := fun eq => (deleteEdges_adj.mp (ht hu)).2
      (Set.mem_singleton_iff.mpr eq.symm)
    have hh : F.Adj x y := deleteEdges_adj.mpr ⟨hx,fun he => hne (Set.mem_singleton_iff.mp he)⟩
    have hle : T.deleteEdges {s(u,v)} ≤ F.deleteEdges {s(x,y)} := by
      intro l k hl
      obtain ⟨ht',he⟩ := deleteEdges_adj.mp hl
      obtain ⟨hG,he'⟩ := deleteEdges_adj.mp (ht ht')
      exact deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨hG,he⟩,he'⟩
    have hr' : (F.deleteEdges {s(x,y)}).Reachable u v := Reachable.mono hle hr
    refine isBridge_iff.mpr ⟨hx,fun hxy => ?_⟩
    apply (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hf hh)).2
    refine trace_step (G := K) ?_ hxy
    intro l k hl
    obtain ⟨hg,he⟩ := deleteEdges_adj.mp hl
    by_cases huv : s(l,k) = s(u,v)
    · rcases Sym2.eq_iff.mp huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr'
      · exact hr'.symm
    have h₁ : F.Adj l k := deleteEdges_adj.mpr ⟨hg,fun h => huv (Set.mem_singleton_iff.mp h)⟩
    exact (show (F.deleteEdges {s(x,y)}).Adj l k from deleteEdges_adj.mpr ⟨h₁,he⟩).reachable

/-- Every edge outside a core containing the possible cycle is a bridge. -/
theorem everyOutsideBridge (h : AtMostOneCycle G) (hc : G.IsAcyclic ∨ ¬T.IsAcyclic)
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U ∧ G.Adj i j) (i j) (hi : i ∉ U)
    (hij : G.Adj i j) : G.IsBridge s(i,j) := by
  rcases hc with ha | ht
  · exact isAcyclic_iff_forall_adj_isBridge.mp ha hij
  apply skipped_bridge h hij _ ht
  intro a b h
  obtain ⟨ha,hb,hab⟩ := hT a b h
  refine deleteEdges_adj.mpr ⟨hab,?_⟩
  intro he
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h' | h'
  · exact hi (h'.1 ▸ ha)
  · exact hi (h'.2 ▸ hb)

end RandomLift
