import RandomLift.Full.Median

/-! Two-centre geometry on the global vertex type, with isolated exterior. -/

open SimpleGraph Finset
noncomputable section

namespace RandomLift

variable {ι : Type*} {G K : SimpleGraph ι} {U : Set ι}

private def inc (G : SimpleGraph ι) (U : Set ι) : G.induce U →g G :=
  { toFun := Subtype.val, map_rel' := fun h => h }

private theorem restrict_walk (hU : ∀ a ∈ U, ∀ b, G.Adj a b → b ∈ U)
    {i j : ι} (p : G.Walk i j) (hi : i ∈ U) (hj : j ∈ U) :
    ∃ q : (G.induce U).Walk ⟨i,hi⟩ ⟨j,hj⟩, q.map (inc G U) = p := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a b c hab p ih =>
    have hb := hU a hi b hab
    obtain ⟨q,hq⟩ := ih hb hj
    refine ⟨.cons (show (G.induce U).Adj ⟨a,hi⟩ ⟨b,hb⟩ from hab) q,?_⟩
    rw [Walk.map_cons,hq]

theorem induced_no_cycle (h : (K.induce U).IsAcyclic)
    (hU : ∀ a ∈ U, ∀ b, K.Adj a b → b ∈ U)
    {i : ι} (hi : i ∈ U) (p : K.Walk i i) : ¬p.IsCycle := by
  obtain ⟨q,hq⟩ := restrict_walk hU p hi hi
  intro hp
  rw [← hq] at hp
  exact h q ((Walk.map_isCycle_iff_of_injective (f := inc K U)
    Subtype.val_injective).mp hp)

private theorem acyclic_le (h : (G.induce U).IsAcyclic) (hle : K ≤ G) :
    (K.induce U).IsAcyclic := by
  have hh : K.induce U ≤ G.induce U := fun _ _ he => hle he
  intro i p hp
  exact h (p.mapLe hh) ((Walk.mapLe_isCycle hh).mpr hp)

theorem induced_cut_component (h : AtMostOneCycle (G.induce U)) :
    (G.induce U).IsAcyclic ∨ ∃ a b, G.Adj a b ∧ a ∈ U ∧
      ((G.deleteEdges {s(a,b)}).induce U).IsAcyclic := by
  classical
  obtain ⟨t,ht,hc⟩ := h
  by_cases he : t.card = 0
  · rw [card_eq_zero.mp he,coe_empty,deleteEdges_empty] at hc
    exact Or.inl hc
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
  rw [coe_singleton] at hc
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : (G.induce U).Adj a b
    · refine Or.inr ⟨a.1,b.1,hab,a.2,?_⟩
      have he : (G.deleteEdges {s(a.1,b.1)}).induce U =
          (G.induce U).deleteEdges {s(a,b)} := by
        ext x y
        change (G.deleteEdges {s(a.1,b.1)}).Adj x.1 y.1 ↔ _
        rw [deleteEdges_adj,deleteEdges_adj]
        simp only [Set.mem_singleton_iff,Sym2.eq_iff,Subtype.ext_iff]
        rfl
      rw [he]
      exact hc
    · have he : (G.induce U).deleteEdges {s(a,b)} = G.induce U := by
        rw [deleteEdges_eq_self,Set.disjoint_singleton_right]
        exact hab
      rw [he] at hc
      exact Or.inl hc

private theorem patch {x y : ι}
    (hcover : ∀ a b, G.Adj a b → G.Reachable x a ∨ G.Reachable y a)
    (hle : K ≤ G) (h₁ : (K.induce {a | G.Reachable x a}).IsAcyclic)
    (h₂ : (K.induce {a | G.Reachable y a}).IsAcyclic) : K.IsAcyclic := by
  intro i p hp
  cases p with
  | nil => simp at hp
  | cons h p =>
    rcases hcover _ _ (hle h) with hi | hi
    · exact induced_no_cycle h₁ (fun _ ha _ hab => ha.trans (hle hab).reachable) hi _ hp
    · exact induced_no_cycle h₂ (fun _ ha _ hab => ha.trans (hle hab).reachable) hi _ hp

theorem cut_two_components {x y : ι}
    (hcover : ∀ a b, G.Adj a b → G.Reachable x a ∨ G.Reachable y a)
    (h₁ : AtMostOneCycle (G.induce {a | G.Reachable x a}))
    (h₂ : AtMostOneCycle (G.induce {a | G.Reachable y a})) :
    G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w z, G.Adj u v ∧ G.Adj w z ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,z)}).IsAcyclic) := by
  rcases induced_cut_component h₁ with hx | ⟨u,v,hu,hxu,hx⟩
  · rcases induced_cut_component h₂ with hy | ⟨w,z,hw,_,hy⟩
    · exact Or.inl (patch hcover le_rfl hx hy)
    · exact Or.inr (Or.inl ⟨w,z,hw,patch hcover (deleteEdges_le _)
        (acyclic_le hx (deleteEdges_le _)) hy⟩)
  · rcases induced_cut_component h₂ with hy | ⟨w,z,hw,hyw,hy⟩
    · exact Or.inr (Or.inl ⟨u,v,hu,patch hcover (deleteEdges_le _) hx
        (acyclic_le hy (deleteEdges_le _))⟩)
    · by_cases h : G.Reachable u w
      · have hxy : G.Reachable x y := hxu.trans (h.trans hyw.symm)
        have he : {a | G.Reachable x a} = {a | G.Reachable y a} := by
          ext a
          exact ⟨fun h => hxy.symm.trans h,fun h => hxy.trans h⟩
        refine Or.inr (Or.inl ⟨u,v,hu,patch hcover (deleteEdges_le _) hx ?_⟩)
        rw [← he]
        exact hx
      · exact Or.inr (Or.inr ⟨u,v,w,z,hu,hw,h,patch hcover
          ((deleteEdges_le _).trans (deleteEdges_le _))
          (acyclic_le hx (deleteEdges_le _))
          (acyclic_le hy (deleteEdges_mono (deleteEdges_le _)))⟩)

/-- Keeping the ambient vertex type and isolating all exterior vertices
does not change the component diameter bound. The two exceptional edges,
when both are needed, belong to distinct connected components. -/
theorem global_pairBall {G₀ G : SimpleGraph ι} {x y : ι} {r R : ℕ} (hr : 3*r+1 ≤ R)
    (h : ∀ c, AtMostOneCycle (G₀.induce (ball G₀ c R)))
    (hAdj : ∀ u v, G.Adj u v ↔
      u ∈ pairBall G₀ x y r ∧ v ∈ pairBall G₀ x y r ∧ G₀.Adj u v) :
    (∀ i j, G.dist i j ≤ 4*r+1) ∧
    (G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w z, G.Adj u v ∧ G.Adj w z ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,z)}).IsAcyclic)) := by
  let P := pairBall G₀ x y r
  let F := G₀.induce P
  have hP : ∀ a ∈ P, ∀ b, G.Adj a b → b ∈ P :=
    fun _ _ _ hab => ((hAdj _ _).mp hab).2.1
  have hsub (a b : ι) (ha : a ∈ P) (h : G.Reachable a b) : b ∈ P := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih (hP _ ha _ h)
  let f : F →g G :=
    { toFun := Subtype.val, map_rel' := fun {u v} h => (hAdj _ _).mpr ⟨u.2,v.2,h⟩ }
  let g : G.induce P →g F := { toFun := id, map_rel' := fun h => ((hAdj _ _).mp h).2.2 }
  have hpre (a b : ι) (ha : a ∈ P) (hab : G.Reachable a b) :
      F.Reachable ⟨a,ha⟩ ⟨b,hsub a b ha hab⟩ := by
    obtain ⟨q,_⟩ := restrict_walk hP hab.some ha (hsub _ _ ha hab)
    exact (q.map g).reachable
  have hcover (a b : ι) (hab : G.Adj a b) : G.Reachable x a ∨ G.Reachable y a := by
    have ha : a ∈ P := ((hAdj _ _).mp hab).1
    rcases ha with ha | ha
    · have hm := induced_mem_ball (G := G₀) (x := x) (r := r) (U := P)
        Set.subset_union_left (u := ⟨a,Or.inl ha⟩) ha
      exact Or.inl (hm.1.some.map f).reachable
    · have hm := induced_mem_ball (G := G₀) (x := y) (r := r) (U := P)
        Set.subset_union_right (u := ⟨a,Or.inr ha⟩) ha
      exact Or.inr (hm.1.some.map f).reachable
  have hok (a : ι) (ha : a ∈ P) :
      AtMostOneCycle (G.induce {b | G.Reachable a b}) := by
    obtain ⟨c,hc⟩ := pairBall_component G₀ x y r ⟨a,ha⟩
    let m : {b | G.Reachable a b} → ball G₀ c R := fun b =>
      ⟨b.1,ball_mono _ _ hr (hc _ (hpre a b.1 ha b.2)).2⟩
    apply (h c).of_injective m
    · intro u v he
      exact Subtype.ext (congrArg (fun z : ball G₀ c R => z.1) he)
    · intro u v huv
      exact ((hAdj _ _).mp huv).2.2
  refine ⟨?_,cut_two_components hcover (hok x (left_mem_pairBall ..)) (hok y (right_mem_pairBall ..))⟩
  intro i j
  by_cases hij : G.Reachable i j
  · by_cases hi : i ∈ P
    · have hh := hpre i j hi hij
      obtain ⟨p,hp⟩ := hh.exists_walk_length_eq_dist
      have hle := G.dist_le (p.map f)
      rw [Walk.length_map,hp] at hle
      exact hle.trans (pairBall_diameter hh)
    · obtain ⟨p⟩ := hij
      cases p with
      | nil => rw [dist_self]; omega
      | cons hab _ => exact (hi ((hAdj _ _).mp hab).1).elim
  · rw [dist_eq_zero_of_not_reachable hij]
    omega

end RandomLift
