import RandomLift.Geometry

/-!
# A connected core containing the possible cycle

Outside the core the graph is a forest. Each outside component is
attached to the core by at most one edge, including its two endpoints.
-/

noncomputable section
open SimpleGraph Finset

namespace RandomLift

variable {X : Type*} {G K : SimpleGraph X} {U : Set X}

private def includeInduced (G : SimpleGraph X) (U : Set X) : G.induce U →g G :=
  { toFun := Subtype.val, map_rel' := fun h => h }

private theorem induced_acyclic (h : G.IsAcyclic) (U : Set X) : (G.induce U).IsAcyclic := by
  intro x w hw
  exact h (w.map (includeInduced G U))
    (Walk.IsCycle.map (f := includeInduced G U) Subtype.val_injective hw)

private theorem connected_delete (hc : G.Connected) (hna : ¬G.IsAcyclic)
    (u v : X) (he : (G.deleteEdges {s(u,v)}).IsAcyclic) :
    (G.deleteEdges {s(u,v)}).Connected := by
  apply hc.connected_delete_edge_of_not_isBridge
  intro hbr
  apply hna
  intro a p hp
  have h := (isBridge_iff_mem_and_forall_cycle_not_mem.mp hbr).2 p hp
  have h' : ∀ e ∈ p.edges, e ∉ ({s(u,v)} : Set (Sym2 X)) := by
    intro e hmem heq
    exact h ((Set.mem_singleton_iff.mp heq) ▸ hmem)
  exact he _ (hp.toDeleteEdges G {s(u,v)} h')

/-- The only edge one may need to cut is internal to the core. -/
private theorem cut_inside (h : AtMostOneCycle G) (hc : G.IsAcyclic ∨ ¬(G.induce U).IsAcyclic) :
    ∃ K : SimpleGraph X, K.IsAcyclic ∧
      (∀ x y, y ∉ U → (K.Adj x y ↔ G.Adj x y)) ∧
      ((G.induce U).Connected → (K.induce U).Connected) := by
  classical
  rcases hc with hG | hn
  · exact ⟨G,hG,fun _ _ _ => Iff.rfl,id⟩
  obtain ⟨t,ht,ha⟩ := h
  by_cases he : t.card = 0
  · rw [card_eq_zero.mp he,coe_empty,deleteEdges_empty] at ha
    exact ⟨G,ha,fun _ _ _ => Iff.rfl,id⟩
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
  rw [coe_singleton] at ha
  obtain ⟨a,b,rfl⟩ : ∃ a b : U, e = s(a.1,b.1) := by
    by_contra hne
    have heq : (G.deleteEdges {e}).induce U = G.induce U := by
      ext a b
      change (G.deleteEdges {e}).Adj a b ↔ G.Adj a b
      rw [deleteEdges_adj]
      exact and_iff_left (fun hh => hne ⟨a,b,(Set.mem_singleton_iff.mp hh).symm⟩)
    exact hn (heq ▸ induced_acyclic ha U)
  refine ⟨_,ha,?_,?_⟩
  · intro x y hy
    rw [deleteEdges_adj]
    refine and_iff_left ?_
    intro h
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
    · exact hy (h.2.symm ▸ b.2)
    · exact hy (h.2.symm ▸ a.2)
  · intro hU
    have heq : (G.deleteEdges {s(a.1,b.1)}).induce U =
        (G.induce U).deleteEdges {s(a,b)} := by
      ext x y
      change (G.deleteEdges {s(a.1,b.1)}).Adj x.1 y.1 ↔ _
      rw [deleteEdges_adj,deleteEdges_adj]
      simp only [Set.mem_singleton_iff,Sym2.eq_iff,Subtype.ext_iff]
      rfl
    rw [heq]
    apply connected_delete hU hn
    rw [← heq]
    exact induced_acyclic ha U

theorem outside_acyclic (h : AtMostOneCycle G) (hc : G.IsAcyclic ∨ ¬(G.induce U).IsAcyclic) :
    (G.induce Uᶜ).IsAcyclic := by
  obtain ⟨K,hK,hout,_⟩ := cut_inside h hc
  have heq : K.induce Uᶜ = G.induce Uᶜ := by
    ext a b
    exact hout _ _ b.2
  rw [← heq]
  exact induced_acyclic hK _

private theorem inside_path {u v : U} (h : (K.induce U).Reachable u v) :
    ∃ w : K.Walk u.1 v.1, w.IsPath ∧ ∀ x ∈ w.support, x ∈ U := by
  obtain ⟨p,hp,_⟩ := h.exists_path_of_dist
  refine ⟨p.map (includeInduced K U),?_,?_⟩
  · exact Walk.map_isPath_of_injective (f := includeInduced K U) Subtype.val_injective hp
  · intro x hx
    rw [Walk.support_map] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.2

/-- B.geometry. Two edges from one outside component into the core must be
the same unoriented edge. The conclusion also rules out adjacent boundary
heads, since adjacent vertices in the complement are reachable there. -/
theorem attachment (h : AtMostOneCycle G) (hU : (G.induce U).Connected)
    (hc : G.IsAcyclic ∨ ¬(G.induce U).IsAcyclic)
    {u v : U} {a b : ↥(Uᶜ)} (hua : G.Adj u a) (hvb : G.Adj v b)
    (hab : (G.induce Uᶜ).Reachable a b) : u = v ∧ a = b := by
  obtain ⟨K,hK,hout,hin⟩ := cut_inside h hc
  have heq : K.induce Uᶜ = G.induce Uᶜ := by
    ext x y
    exact hout _ _ y.2
  rw [← heq] at hab
  obtain ⟨p,hp,hps⟩ := inside_path (hin hU u v)
  obtain ⟨q,hq,hqs⟩ := inside_path hab.symm
  have h₁ := (hout _ _ a.2).mpr hua
  have h₂ := (hout _ _ b.2).mpr hvb
  have hp' : (Walk.cons h₁.symm p).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨hp,fun hx => a.2 (hps _ hx)⟩
  have hq' : (Walk.cons h₂ q).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨hq,fun hx => hqs _ hx v.2⟩
  have he : Walk.cons h₁.symm p = (Walk.cons h₂ q).reverse :=
    congrArg Subtype.val (hK.path_unique ⟨_,hp'⟩ ⟨_,hq'.reverse⟩)
  have hu : u.1 ∈ (Walk.cons h₁.symm p).support :=
    List.Mem.tail _ p.start_mem_support
  have hb : b.1 ∈ (Walk.cons h₂ q).support := List.Mem.tail _ q.start_mem_support
  have hb' : b.1 ∈ (Walk.cons h₁.symm p).support := by
    rwa [he,Walk.support_reverse,List.mem_reverse]
  rw [he,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hu
  rw [Walk.support_cons,List.mem_cons] at hb'
  exact ⟨Subtype.ext (hu.resolve_right fun h => hqs _ h u.2),
    Subtype.ext (hb'.resolve_right fun h => b.2 (hps _ h)).symm⟩

private theorem reach_attachment {x y : X} (p : G.Walk x y) (hx : x ∉ U) (hy : y ∈ U) :
    ∃ e : U × ↥(Uᶜ), G.Adj e.1 e.2 ∧ (G.induce Uᶜ).Reachable ⟨x,hx⟩ e.2 := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons a b c h p ih =>
    by_cases hb : b ∈ U
    · exact ⟨(⟨b,hb⟩,⟨a,hx⟩),h.symm,Reachable.rfl⟩
    · obtain ⟨e,he,hr⟩ := ih hb hy
      have hh : (G.induce Uᶜ).Adj ⟨a,hx⟩ ⟨b,hb⟩ := h
      exact ⟨e,he,hh.reachable.trans hr⟩

/-- Each outside component in a connected ambient graph actually has a
unique attaching edge. -/
theorem unique_attachment (hg : G.Connected) (h : AtMostOneCycle G)
    (hU : (G.induce U).Connected) (hc : G.IsAcyclic ∨ ¬(G.induce U).IsAcyclic)
    (a : ↥(Uᶜ)) :
    ∃! e : U × ↥(Uᶜ), G.Adj e.1 e.2 ∧ (G.induce Uᶜ).Reachable a e.2 := by
  obtain ⟨u⟩ := hU.nonempty
  obtain ⟨e,he,hr⟩ := reach_attachment (U := U) (hg a.1 u.1).some a.2 u.2
  refine ⟨e,⟨he,hr⟩,?_⟩
  intro f hf
  obtain ⟨h₁,h₂⟩ := attachment h hU hc hf.1 he (hf.2.symm.trans hr)
  exact Prod.ext h₁ h₂

end RandomLift
