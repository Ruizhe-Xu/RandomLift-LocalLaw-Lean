import RandomLift.Geometry

/-! First meeting of a third path with a shortest path. -/

open SimpleGraph

namespace RandomLift

variable {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}

omit [DecidableEq ι] in
private theorem first_meeting {i j x y : ι} (P : G.Walk i j) (w : G.Walk x y)
    (hw : w.IsPath) (hy : y ∈ P.support) :
    ∃ a ∈ P.support, ∃ t : G.Walk x a, t.support ⊆ w.support ∧ t.IsPath ∧
      ∀ b (u : G.Walk a b), u.IsPath → u.support ⊆ P.support → (t.append u).IsPath := by
  induction w with
  | nil => exact ⟨_,hy,.nil,List.Subset.refl _,Walk.IsPath.nil,fun _ _ h _ => h⟩
  | @cons x y z h w ih =>
    by_cases hx : x ∈ P.support
    · exact ⟨x,hx,.nil,by simp,Walk.IsPath.nil,fun _ _ h _ => h⟩
    obtain ⟨hw,hxw⟩ := (Walk.cons_isPath_iff _ _).mp hw
    obtain ⟨a,ha,t,hsub,ht,hall⟩ := ih hw hy
    refine ⟨a,ha,.cons h t,?_,(Walk.cons_isPath_iff _ _).mpr
      ⟨ht,fun hm => hxw (hsub hm)⟩,?_⟩
    · simp only [Walk.support_cons]
      exact List.cons_subset_cons _ hsub
    · intro b u hu hsub'
      rw [Walk.cons_append,Walk.cons_isPath_iff]
      refine ⟨hall b u hu hsub',?_⟩
      rw [Walk.mem_support_append_iff]
      exact fun he => he.elim (fun he => hxw (hsub he)) (fun he => hx (hsub' he))

/-- The branch point on the selected shortest path works simultaneously for
all three concatenations. Acyclicity is needed only for uniqueness of the
paths, so existence in this form also holds on general simple graphs. -/
theorem median_cut (_ht : G.IsAcyclic) (i j : ι) :
    ∃ s : Finset ι, s.card ≤ G.dist i j + 1 ∧
    ∀ x, G.Reachable i x → G.Reachable x j →
      ∃ a ∈ s, ∃ (p : G.Walk i a) (q : G.Walk a j) (r : G.Walk a x),
      p.IsPath ∧ q.IsPath ∧ r.IsPath ∧ (p.append q).IsPath ∧ (p.append r).IsPath ∧
        (r.reverse.append q).IsPath := by
  by_cases hij : G.Reachable i j
  · obtain ⟨P,hP,hlen⟩ := hij.exists_path_of_dist
    refine ⟨P.support.toFinset,?_,?_⟩
    · apply (List.toFinset_card_le _).trans
      rw [Walk.length_support,hlen]
    intro x hx _
    obtain ⟨w,hw,_⟩ := hx.symm.exists_path_of_dist
    obtain ⟨a,ha,t,_,ht,hall⟩ := first_meeting P w hw P.start_mem_support
    refine ⟨a,List.mem_toFinset.mpr ha,P.takeUntil a ha,P.dropUntil a ha,t.reverse,
      hP.takeUntil ha,hP.dropUntil ha,ht.reverse,?_,?_,?_⟩
    · rwa [Walk.take_spec]
    · have hs : (P.takeUntil a ha).reverse.support ⊆ P.support := by
        rw [Walk.support_reverse]
        exact fun _ hm => P.support_takeUntil_subset ha (List.mem_reverse.mp hm)
      have h := (hall i _ (hP.takeUntil ha).reverse hs).reverse
      rwa [Walk.reverse_append,Walk.reverse_reverse] at h
    · rw [Walk.reverse_reverse]
      exact hall j _ (hP.dropUntil ha) (P.support_dropUntil_subset ha)
  · exact ⟨∅,by simp,fun _ hx hy => (hij (hx.trans hy)).elim⟩

omit [DecidableEq ι] in
private theorem before_cut {u v x y : ι} (p : G.Walk x y) :
    let K := G.deleteEdges {s(u,v)}
    x ∈ ball K y p.length ∨ x ∈ ball K u p.length ∨ x ∈ ball K v p.length := by
  let K := G.deleteEdges {s(u,v)}
  induction p with
  | nil => exact Or.inl (center_mem_ball ..)
  | @cons a b c h p ih =>
    by_cases he : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp he with ⟨he,_⟩ | ⟨he,_⟩
      · subst a
        exact Or.inr (Or.inl (center_mem_ball ..))
      · subst a
        exact Or.inr (Or.inr (center_mem_ball ..))
    have hab : K.Adj a b := deleteEdges_adj.mpr ⟨h,he⟩
    have hc (z : ι) (hz : b ∈ ball K z p.length) : a ∈ ball K z (p.length+1) :=
      ball_trans hz (adjacent_mem_ball (Or.inr hab.symm))
    exact ih.imp (hc _) (fun h => h.imp (hc _) (hc _))

omit [DecidableEq ι] in
private theorem induce_reach {K : SimpleGraph ι} {u i j : ι} {U : Set ι}
    (h : ∀ x, G.Reachable x u → x ∈ U) (hle : K ≤ G)
    (p : K.Walk i j) (hi : G.Reachable i u) (hj : G.Reachable j u) :
    (K.induce U).Reachable ⟨i,h i hi⟩ ⟨j,h j hj⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab p ih =>
    have hb := (hle hab).symm.reachable.trans hi
    have he : (K.induce U).Adj ⟨a,h a hi⟩ ⟨b,h b hb⟩ := hab
    exact he.reachable.trans (ih hb hj)

omit [DecidableEq ι] in
/-- After removing an edge, any component affected by the deletion lies in
the union of two radius-D balls for the new graph. -/
theorem dist_delete_le {D : ℕ} (hd : ∀ i j, G.dist i j ≤ D) (u v i j : ι) :
    (G.deleteEdges {s(u,v)}).dist i j ≤ 4*D + 1 := by
  let K := G.deleteEdges {s(u,v)}
  change K.dist i j ≤ _
  by_cases hij : K.Reachable i j
  · have hle : K ≤ G := G.deleteEdges_le _
    have hcov (x : ι) (hx : G.Reachable x u) : x ∈ pairBall K u v D := by
      obtain ⟨p,hp⟩ := hx.exists_walk_length_eq_dist
      have h := hp.le.trans (hd x u)
      rcases before_cut (u := u) (v := v) p with h'|h'|h'
      · exact Or.inl (ball_mono _ _ h h')
      · exact Or.inl (ball_mono _ _ h h')
      · exact Or.inr (ball_mono _ _ h h')
    have hij' : G.Reachable i j := (hij.some.mapLe hle).reachable
    by_cases hi : G.Reachable i u
    · have hj := hij'.symm.trans hi
      have h := induce_reach hcov hle hij.some hi hj
      obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
      let f : K.induce (pairBall K u v D) →g K :=
        { toFun := Subtype.val, map_rel' := fun h => h }
      have hh := K.dist_le (p.map f)
      rw [Walk.length_map,hp] at hh
      exact hh.trans (pairBall_diameter h)
    · obtain ⟨p,hp⟩ := hij'.exists_walk_length_eq_dist
      rcases before_cut (u := u) (v := v) p with hm|hm|hm
      · have ht := hm.2.trans (hp.le.trans (hd i j))
        rw [SimpleGraph.dist_comm]
        exact ht.trans (by omega)
      · exact (hi ((hm.1.symm.some.mapLe hle).reachable)).elim
      · by_cases huv : G.Adj u v
        · exact (hi (((hm.1.symm.some.mapLe hle).reachable).trans huv.symm.reachable)).elim
        · have he : G ≤ K := by
            intro a b hab
            refine deleteEdges_adj.mpr ⟨hab,?_⟩
            intro h
            exact huv (G.mem_edgeSet.mp (show s(u,v) ∈ G.edgeSet from
              (Set.mem_singleton_iff.mp h) ▸ (show s(a,b) ∈ G.edgeSet from hab)))
          have heq := le_antisymm hle he
          rw [heq]
          exact (hd _ _).trans (by omega)
  · rw [dist_eq_zero_of_not_reachable hij]
    omega

end RandomLift
