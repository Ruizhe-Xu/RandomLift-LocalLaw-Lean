import RandomLift.Full.Propagation
import RandomLift.Full.StubCount

/-! Partition the types of neighbors of an interior vertex into those
seen in the induced graph and those supplied by outgoing slots. -/
noncomputable section
open Finset SimpleGraph RandomLift.Sampling RandomLift.Local
open scoped Classical
namespace RandomLift.Green

variable {V K C : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {ω : Lift H N}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)]
    {p : Code H N C} {s : Slots J K N} {r : Groups J → Bool} {a : K}
    {G : SimpleGraph (V × Fin N)} [DecidableRel G.Adj]

theorem legal_incidence (h : Legal p a r ω s)
    (hAdj : ∀ i j, G.Adj i j ↔ i ∈ p.region ω ∧ j ∈ p.region ω ∧ (liftGraph ω).Adj i j)
    (q : Weight V) (hq : ∀ i j, ¬H.Adj i j → q i j = 0)
    (v : V × Fin N) (hv : v ∈ p.region ω) :
    (∑ j ∈ univ.filter (fun j => origin ω s r (j,a) = v), siteWeight q r j) +
      (∑ u ∈ G.neighborFinset v, q v.1 u.1) = ∑ j, q v.1 j := by
  let T := univ.filter (H.Adj v.1)
  let P := fun j => (j,edgePerm ω v.1 j v.2) ∈ p.region ω
  have he : ∑ j ∈ T, q v.1 j = ∑ j, q v.1 j := by
    refine sum_subset (subset_univ _) fun j _ hj => hq _ _ ?_
    exact fun hadj => hj (mem_filter.mpr ⟨mem_univ _,hadj⟩)
  have hin : ∑ u ∈ G.neighborFinset v, q v.1 u.1 = ∑ j ∈ T.filter P, q v.1 j := by
    refine sum_bij (fun u _ => u.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨j,b⟩ hu
      obtain ⟨_,ht,hb⟩ := (hAdj _ _).mp (mem_neighborFinset _ _ _ |>.mp hu)
      have hbe : edgePerm ω v.1 j v.2 = b := hb.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb.1⟩,by unfold P; rw [hbe]; exact ht⟩
    · intro u hu w hw he
      have h1 := ((hAdj _ _).mp ((mem_neighborFinset _ _ _).mp hu)).2.2.2
      have h2 := ((hAdj _ _).mp ((mem_neighborFinset _ _ _).mp hw)).2.2.2
      change u.1 = w.1 at he
      exact Prod.ext he (h1.symm.trans (by rw [he]; exact h2))
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact ⟨(j,edgePerm ω v.1 j v.2),(mem_neighborFinset _ _ _).mpr
        ((hAdj _ _).mpr ⟨hv,hp,(mem_filter.mp hj).2,rfl⟩),rfl⟩
  have hout : ∑ j ∈ univ.filter (fun j => origin ω s r (j,a) = v), siteWeight q r j =
      ∑ j ∈ T.filter (fun j => ¬ P j), q v.1 j := by
    refine sum_bij (fun j _ => (target ω s r (j,a)).1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : stub ω s r a j ∈ outgoing ω (p.region ω) := h.allStubs ▸ ⟨j,rfl⟩
      rw [stub,(mem_filter.mp hj).2] at hj'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj'.2.1⟩,hj'.2.2⟩
    · intro j hj k hk he
      exact stub_injective ω s r a (Prod.ext
        ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) he)
    · intro j hj
      obtain ⟨ht,hp⟩ := mem_filter.mp hj
      have hm : (v,j) ∈ outgoing ω (p.region ω) := ⟨hv,(mem_filter.mp ht).2,hp⟩
      rw [← h.allStubs] at hm
      obtain ⟨i,hi⟩ := hm
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(Prod.mk.inj hi).1⟩,(Prod.mk.inj hi).2⟩
    · intro j hj
      change _ = q v.1 (target ω s r (j,a)).1
      rw [← (mem_filter.mp hj).2]
      cases hr : r j <;> simp [siteWeight,origin,target,firstSite,secondSite,hr]
  rw [hout,hin,add_comm,sum_filter_add_sum_filter_not,he]

end RandomLift.Green

