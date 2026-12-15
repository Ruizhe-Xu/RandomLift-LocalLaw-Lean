import RandomLift.Full.Ambient
import RandomLift.Full.Attachment
import RandomLift.Full.PairCut

/-!
# Geometry of the restricted collar on the full vertex set

In an ambient graph with at most one cycle, all simple paths between
vertices of a connected set containing that cycle remain in the set.
Consequently restriction to the collar preserves the distance bound
of the ambient graph.
-/

noncomputable section
open SimpleGraph
open scoped Classical
namespace RandomLift

section Paths
variable {X : Type*} {G : SimpleGraph X} {U : Set X} {x y : X}

private theorem first_return (p : G.Walk x y) (hx : x ∉ U) (hy : y ∈ U) :
    ∃ (a : U) (b : ↥(Uᶜ)), a.val ∈ p.support ∧ G.Adj a b ∧
      (G.induce Uᶜ).Reachable ⟨x,hx⟩ b := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons i j k h p ih =>
    by_cases hj : j ∈ U
    · exact ⟨⟨j,hj⟩,⟨i,hx⟩,List.Mem.tail _ p.start_mem_support,h.symm,Reachable.rfl⟩
    obtain ⟨a,b,ha,hab,hr⟩ := ih hj hy
    have hh : (G.induce Uᶜ).Adj ⟨i,hx⟩ ⟨j,hj⟩ := h
    exact ⟨a,b,List.Mem.tail _ ha,hab,hh.reachable.trans hr⟩

theorem path_in_core (h : AtMostOneCycle G) (hU : (G.induce U).Connected)
    (hc : G.IsAcyclic ∨ ¬(G.induce U).IsAcyclic)
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ q : (G.induce U).Walk ⟨x,hx⟩ ⟨y,hy⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons i j k hij p ih =>
    obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have hj : j ∈ U := by
      by_contra hj
      obtain ⟨a,b,ha,hab,hr⟩ := first_return p hj hy
      have hi := (attachment h hU hc (u := ⟨i,hx⟩) (v := a) hij hab hr).1
      have he : i = a.val := congrArg Subtype.val hi
      exact hn (he.symm ▸ ha)
    obtain ⟨q,hq⟩ := ih ht hj hy
    refine ⟨.cons (show (G.induce U).Adj ⟨i,hx⟩ ⟨j,hj⟩ from hij) q,?_⟩
    rw [Walk.length_cons,Walk.length_cons,hq]

end Paths

namespace Sampling.Core
variable {V : Type} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r ℓ : ℕ} {ω : Lift H N} {S U W P : Set (V × Fin N)}
    {G : SimpleGraph (V × Fin N)}

theorem Ambient.component (ha : Ambient ω r ℓ S)
    (hAdj : ∀ i j, G.Adj i j ↔ i ∈ P ∧ j ∈ P ∧ (liftGraph ω).Adj i j)
    (hi : collarSet ω S ℓ ⊆ P)
    (hs : ∀ i ∈ collarSet ω S ℓ, ∀ j, G.Adj i j → j ∈ collarSet ω S ℓ) :
    ∃ a, (∀ b, G.Reachable a b ↔ b ∈ collarSet ω S ℓ) ∧
      AtMostOneCycle (G.induce {b | G.Reachable a b}) ∧
      ∀ i ∈ collarSet ω S ℓ, ∀ j ∈ collarSet ω S ℓ, G.dist i j ≤ 24*r := by
  let T := collarSet ω S ℓ
  obtain ⟨K,hK,hone,hd,_,hsub,hT,hcy⟩ := ha.enclosed_collar (Nat.le_succ ℓ)
  let f : (liftGraph ω).induce T →g G :=
    { toFun := Subtype.val
      map_rel' := fun {i j} h => (hAdj _ _).mpr ⟨hi i.2,hi j.2,h⟩ }
  have hconn : ((liftGraph ω).induce T).Connected := collar_connected ha.connected ℓ
  obtain ⟨a,ha'⟩ := hconn.nonempty
  have hr (b) : G.Reachable a b ↔ b ∈ T := by
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact ha'
      | cons h _ ih => exact ih (hs _ ha' _ h)
    · intro hb
      exact (hconn.preconnected ⟨a,ha'⟩ ⟨b,hb⟩).map f
  refine ⟨a,hr,?_,?_⟩
  · have hsub' : {b | G.Reachable a b} ⊆ K := fun _ hb => hsub ((hr _).mp hb)
    apply (hone.induce_of_subset hsub').of_injective id Function.injective_id
    exact fun _ _ h => ((hAdj _ _).mp h).2.2
  · intro i hti j htj
    let u : K := ⟨i,hsub hti⟩
    let v : K := ⟨j,hsub htj⟩
    let g : ((liftGraph ω).induce K).induce (inside K T) →g G :=
      { toFun := fun a => a.1.1
        map_rel' := fun {a b} h => (hAdj _ _).mpr ⟨hi a.2,hi b.2,h⟩ }
    obtain ⟨p,hp,hp'⟩ := (hK.preconnected u v).exists_path_of_dist
    obtain ⟨q,hq⟩ := path_in_core hone hT hcy p hp hti htj
    have he := G.dist_le (q.map g)
    rw [Walk.length_map,hq,hp'] at he
    exact he.trans (hd u v)

private theorem partition (ha : Enclosed ω r ℓ S)
    (hAdj : ∀ i j, G.Adj i j ↔ i ∈ collarSet ω S ℓ ∧
      j ∈ collarSet ω S ℓ ∧ (liftGraph ω).Adj i j) :
    ∃ U W, Ambient ω r ℓ U ∧ Ambient ω r ℓ W ∧
      collarSet ω S ℓ = collarSet ω U ℓ ∪ collarSet ω W ℓ ∧
      (∀ i ∈ collarSet ω U ℓ, ∀ j, G.Adj i j → j ∈ collarSet ω U ℓ) ∧
      (∀ i ∈ collarSet ω W ℓ, ∀ j, G.Adj i j → j ∈ collarSet ω W ℓ) := by
  rcases ha with ha | ⟨U,W,rfl,hU,hW,hsep⟩
  · have hs : ∀ i ∈ collarSet ω S ℓ, ∀ j, G.Adj i j → j ∈ collarSet ω S ℓ :=
      fun _ _ _ h => ((hAdj _ _).mp h).2.1
    exact ⟨S,S,ha,ha,(Set.union_self _).symm,hs,hs⟩
  have he : collarSet ω (U ∪ W) ℓ = collarSet ω U ℓ ∪ collarSet ω W ℓ := by
    ext i
    constructor
    · rintro ⟨a,h | h,h'⟩
      · exact Or.inl ⟨a,h,h'⟩
      · exact Or.inr ⟨a,h,h'⟩
    · rintro (⟨a,h,h'⟩ | ⟨a,h,h'⟩)
      · exact ⟨a,Or.inl h,h'⟩
      · exact ⟨a,Or.inr h,h'⟩
  have hn (i) (hi : i ∈ collarSet ω U ℓ) (j) (hj : j ∈ collarSet ω W ℓ) (h : G.Adj i j) :
      False :=
    hsep i (collar_mono (Nat.le_succ ℓ) hi) j (collar_mono (Nat.le_succ ℓ) hj)
      (ball_mono _ _ (by omega : 1 ≤ 2*r+1)
        (adjacent_mem_ball (Or.inr ((hAdj _ _).mp h).2.2)))
  refine ⟨U,W,hU,hW,he,?_,?_⟩
  · intro i hi j h
    have hj := ((hAdj _ _).mp h).2.1
    rw [he] at hj
    exact hj.resolve_right fun hw => hn _ hi _ hw h
  · intro i hi j h
    have hj := ((hAdj _ _).mp h).2.1
    rw [he] at hj
    exact hj.resolve_left fun hu => hn _ hu _ hi h.symm

theorem Enclosed.geometry (ha : Enclosed ω r ℓ S)
    (hAdj : ∀ i j, G.Adj i j ↔ i ∈ collarSet ω S ℓ ∧
      j ∈ collarSet ω S ℓ ∧ (liftGraph ω).Adj i j) :
    (∀ i j, G.dist i j ≤ 4*(6*r)+1) ∧
    (G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w t, G.Adj u v ∧ G.Adj w t ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,t)}).IsAcyclic)) := by
  obtain ⟨U,W,hU,hW,he,h₁,h₂⟩ := partition ha hAdj
  obtain ⟨a,ha,hca,hda⟩ := hU.component hAdj (by rw [he]; exact Set.subset_union_left) h₁
  obtain ⟨b,hb,hcb,hdb⟩ := hW.component hAdj (by rw [he]; exact Set.subset_union_right) h₂
  have hcover (i j) (h : G.Adj i j) : G.Reachable a i ∨ G.Reachable b i := by
    rw [ha,hb]
    have hi := ((hAdj _ _).mp h).1
    rwa [he] at hi
  refine ⟨?_,cut_two_components hcover hca hcb⟩
  intro i j
  by_cases h : G.Reachable i j
  · by_cases h' : i ∈ collarSet ω S ℓ
    · rw [he] at h'
      rcases h' with hi | hi
      · have := hda i hi j ((ha j).mp (((ha i).mpr hi).trans h))
        omega
      · have := hdb i hi j ((hb j).mp (((hb i).mpr hi).trans h))
        omega
    · obtain ⟨p⟩ := h
      cases p with
      | nil => rw [dist_self]; omega
      | cons h _ => exact (h' ((hAdj _ _).mp h).1).elim
  · rw [dist_eq_zero_of_not_reachable h]
    omega

end Sampling.Core
end RandomLift
