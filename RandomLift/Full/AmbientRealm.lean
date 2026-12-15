import RandomLift.Full.TrimGeometry

/-! # The common ambient graph used for the comparison with a collar -/

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace RandomLift

variable {X : Type*} {G : SimpleGraph X} {U : Set X}

/-- Isolating exterior vertices does not change the one-cycle test. -/
theorem isolated_cut (h : AtMostOneCycle (G.induce U))
    (hU : ∀ i j, G.Adj i j → i ∈ U) :
    G.IsAcyclic ∨ ∃ a b, G.Adj a b ∧ (G.deleteEdges {s(a,b)}).IsAcyclic := by
  have hf {F : SimpleGraph X} (hF : F ≤ G) (h : (F.induce U).IsAcyclic) :
      F.IsAcyclic := by
    intro i p hp
    cases p with
    | nil => exact hp.not_of_nil
    | cons h' _ =>
      exact induced_no_cycle h (fun _ _ _ e => hU _ _ (hF e.symm)) (hU _ _ (hF h')) _ hp
  rcases induced_cut_component h with ha | ⟨a,b,hab,_,he⟩
  · exact Or.inl (hf le_rfl ha)
  · exact Or.inr ⟨a,b,hab,hf (deleteEdges_le _) he⟩

namespace Local
variable {V : Type} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} (ω : Lift H N)

/-- Global vertex version of the induced graph on K. -/
def restrict (K : Set (Site V N)) : SimpleGraph (Site V N) where
  Adj i j := i ∈ K ∧ j ∈ K ∧ (liftGraph ω).Adj i j
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := fun _ h => h.2.2.ne rfl

theorem restrict_adj (K : Set (Site V N)) (i j : Site V N) :
    (restrict ω K).Adj i j ↔ i ∈ K ∧ j ∈ K ∧ (liftGraph ω).Adj i j := Iff.rfl

theorem restrict_realm {K : Set (Site V N)} {r : ℕ}
    (hc : ((liftGraph ω).induce K).Connected)
    (hone : AtMostOneCycle ((liftGraph ω).induce K))
    (hd : ∀ a b : K, ((liftGraph ω).induce K).dist a b ≤ 24*r) :
    Realm ω (restrict ω K) (6*r) ∧ AtMostOneCycle (restrict ω K) ∧
      (∀ i ∈ K, ∀ j ∈ K, (restrict ω K).Reachable i j) ∧
      (∀ i j, (restrict ω K).dist i j ≤ 24*r) := by
  let G := restrict ω K
  let f : (liftGraph ω).induce K →g G :=
    { toFun := Subtype.val, map_rel' := fun {u v} h => ⟨u.2,v.2,h⟩ }
  have h₁ : AtMostOneCycle (G.induce K) :=
    hone.of_injective id Function.injective_id (fun _ _ h => h.2.2)
  have hcut := isolated_cut h₁ (fun _ _ h => h.1)
  have hm : AtMostOneCycle G := by
    rcases hcut with ha | ⟨a,b,_,he⟩
    · exact ⟨∅,by simp,by simpa using ha⟩
    · exact ⟨{s(a,b)},by simp,by simpa using he⟩
  have hdi : ∀ a b, G.dist a b ≤ 24*r := by
    intro i j
    by_cases h : G.Reachable i j
    · by_cases he : i = j
      · rw [he,dist_self]; omega
      have hh {a b} (hne : a ≠ b) (h : G.Reachable a b) : a ∈ K := by
        obtain ⟨p⟩ := h
        cases p with
        | nil => exact (hne rfl).elim
        | cons h _ => exact h.1
      let u : K := ⟨i,hh he h⟩
      let v : K := ⟨j,hh (Ne.symm he) h.symm⟩
      obtain ⟨p,hp⟩ := (hc.preconnected u v).exists_walk_length_eq_dist
      have hl := G.dist_le (p.map f)
      rw [Walk.length_map,hp] at hl
      exact hl.trans ((hd u v).trans (by omega))
    · rw [dist_eq_zero_of_not_reachable h]; omega
  refine ⟨⟨fun _ _ h => h.2.2,fun a b => (hdi a b).trans (by omega),hcut.imp_right Or.inl⟩,hm,
    fun a ha b hb => (hc.preconnected ⟨a,ha⟩ ⟨b,hb⟩).map f,hdi⟩


end Local

namespace Sampling.Core
open Local

variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r i ℓ : ℕ} {ω : Lift H N} {S : Set (Site V N)} {T : SimpleGraph (Site V N)}

theorem Ambient.realm (ha : Ambient ω r ℓ S) (hi : i ≤ ℓ+1)
    (hT : ∀ u v, T.Adj u v ↔ u ∈ collarSet ω S i ∧
      v ∈ collarSet ω S i ∧ (liftGraph ω).Adj u v) :
    ∃ K, Realm ω (Local.restrict ω K) (6*r) ∧
      Nonempty (Trim (Local.restrict ω K) T (collarSet ω S i)) ∧
      (∀ a ∈ collarSet ω S (ℓ+1), ball (liftGraph ω) a r ⊆ K) ∧
      AtMostOneCycle (Local.restrict ω K) ∧
      (∀ a ∈ K, ∀ b ∈ K, (Local.restrict ω K).Reachable a b) ∧
      (∀ a b, (Local.restrict ω K).dist a b ≤ 24*r) := by
  obtain ⟨K,hK,h1,hd,hball,hsub,hc,hcy⟩ := ha.enclosed_collar hi
  obtain ⟨hR,hone,hr,hd'⟩ := restrict_realm ω hK h1 hd
  let G := Local.restrict ω K
  let W := collarSet ω S i
  have inner (a b) : T.Adj a b ↔ a ∈ W ∧ b ∈ W ∧ G.Adj a b := by
    rw [hT]
    exact ⟨fun h => ⟨h.1,h.2.1,hsub h.1,hsub h.2.1,h.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩⟩
  have hg : G.IsAcyclic ∨ ¬T.IsAcyclic := by
    rcases hcy with ha | hn
    · left
      have h' : (G.induce K).IsAcyclic := by
        let f : G.induce K →g (liftGraph ω).induce K :=
          { toFun := id, map_rel' := fun h => h.2.2 }
        intro a p hp
        exact ha (p.map f) (hp.map Function.injective_id)
      intro a p hp
      cases p with
      | nil => exact hp.not_of_nil
      | cons h _ => exact induced_no_cycle h' (fun _ _ _ e => e.2.1) h.1 _ hp
    · right
      let f : ((liftGraph ω).induce K).induce (inside K W) →g T :=
        { toFun := fun a => a.1.1, map_rel' := fun {a b} h => (hT _ _).mpr ⟨a.2,b.2,h⟩ }
      have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
      intro ht
      apply hn
      intro a p hp
      exact ht (p.map f) (hp.map hf)
  refine ⟨K,hR,Trim.nonempty inner ?_ ?_ (everyOutsideBridge hone hg
    (fun a b => (inner a b).mp)),hball,hone,hr,hd'⟩
  · obtain ⟨a,ha⟩ := (collar_connected ha.connected i).nonempty
    intro u v h
    exact ⟨a,ha,hr _ h.1 _ (hsub ha)⟩
  · intro a ha' b hb _
    let f : (liftGraph ω).induce W →g T :=
      { toFun := Subtype.val, map_rel' := fun {a b} h => (hT _ _).mpr ⟨a.2,b.2,h⟩ }
    exact ((collar_connected ha.connected i).preconnected ⟨a,ha'⟩ ⟨b,hb⟩).map f

theorem Realizes.near_ambient {R : ℕ} {c : ℝ} {x y : Site V N}
    (h : Realizes (liftGraph ω) x y r S) (hR : 12*r ≤ R) (hω : ω ∈ barOmega H N R c)
    (hℓ : ℓ+2 ≤ r) (hne : y ∈ ball (liftGraph ω) x (2*r+1)) :
    Ambient ω r ℓ S := by
  have hn : y ∈ ball (liftGraph ω) x (8*r) := ball_mono _ _ (by omega) hne
  rw [Realizes,if_pos hn] at h
  obtain ⟨t,p,q,hp,hq,rfl⟩ := h
  have hk := hp.le.trans hn.2
  exact ambient_piece hk (by rwa [show 8*r+2*r=10*r by omega]) (le_refl _)
    hR hω (by omega)

end Sampling.Core
end RandomLift

namespace RandomLift.Local
open Sampling Sampling.Core

variable {V : Type} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N d ℓ : ℕ} {ω : Lift H N} {S : Set (Site V N)} {u v : Site V N}

/-- Close endpoints lie in a common ambient piece. Every edge in
the full collar with one endpoint in that piece stays in it. -/
theorem component_piece (h : Enclosed ω d ℓ S) (hu : u ∈ collarSet ω S ℓ)
    (hv : v ∈ collarSet ω S ℓ) (hne : v ∈ ball (liftGraph ω) u (2*d+1)) :
    ∃ U, Ambient ω d ℓ U ∧ u ∈ collarSet ω U ℓ ∧ v ∈ collarSet ω U ℓ ∧
      collarSet ω U ℓ ⊆ collarSet ω S ℓ ∧
      ∀ a ∈ collarSet ω U ℓ, ∀ b ∈ collarSet ω S ℓ, (liftGraph ω).Adj a b →
        b ∈ collarSet ω U ℓ := by
  rcases h with ha | ⟨U,W,rfl,hU,hW,hsep⟩
  · exact ⟨S,ha,hu,hv,Set.Subset.refl _,fun _ _ _ hb _ => hb⟩
  have he : collarSet ω (U ∪ W) ℓ = collarSet ω U ℓ ∪ collarSet ω W ℓ := by
    ext i
    constructor
    · rintro ⟨a,h | h,h'⟩
      · exact Or.inl ⟨a,h,h'⟩
      · exact Or.inr ⟨a,h,h'⟩
    · rintro (⟨a,h,h'⟩ | ⟨a,h,h'⟩)
      · exact ⟨a,Or.inl h,h'⟩
      · exact ⟨a,Or.inr h,h'⟩
  have hn (i) (hi : i ∈ collarSet ω U ℓ) (j) (hj : j ∈ collarSet ω W ℓ) :
      j ∉ ball (liftGraph ω) i (2*d+1) :=
    hsep i (collar_mono (Nat.le_succ ℓ) hi) j (collar_mono (Nat.le_succ ℓ) hj)
  rw [he] at hu hv ⊢
  rcases hu with hu | hu
  · refine ⟨U,hU,hu,hv.resolve_right (fun h => hn _ hu _ h hne),Set.subset_union_left,?_⟩
    intro a ha b hb h
    exact hb.resolve_right (fun hh => hn _ ha _ hh
      (ball_mono _ _ (by omega) (adjacent_mem_ball (Or.inr h))))
  · refine ⟨W,hW,hu,hv.resolve_left (fun h => hn _ h _ hu (ball_symm hne)),
      Set.subset_union_right,?_⟩
    intro a ha b hb h
    exact hb.resolve_left (fun hh => hn _ hh _ ha
      (ball_mono _ _ (by omega) (adjacent_mem_ball (Or.inr h.symm))))

end RandomLift.Local

namespace RandomLift.Local
open Matrix

variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω : Lift H N} {x y : Site V N} {q : Weight V} {z : ℂ}

/-- Equality of the inverse entries in a full collar and any union of
its connected components containing the endpoints. -/
theorem component_inverse {U T : Set (Site V N)}
    (h : U ⊆ T) (hc : ∀ a ∈ U, ∀ b ∈ T, (liftGraph ω).Adj a b → b ∈ U)
    (hx : x ∈ U) (hy : y ∈ U)
    (hT : IsUnit (frozen (Local.restrict ω T) q z))
    (hU : IsUnit (frozen (Local.restrict ω U) q z)) :
    (frozen (Local.restrict ω T) q z)⁻¹ x y = (frozen (Local.restrict ω U) q z)⁻¹ x y := by
  let f : U → Site V N := Subtype.val
  let A := frozen (Local.restrict ω T) q z
  let B := frozen (Local.restrict ω U) q z
  have hf : Function.Injective f := Subtype.val_injective
  have hadj (i : U) (j : Site V N) :
      (Local.restrict ω T).Adj (f i) j ↔ (Local.restrict ω U).Adj (f i) j :=
    ⟨fun e => ⟨i.2,hc _ i.2 _ e.2.1 e.2.2,e.2.2⟩,fun e => ⟨h i.2,h e.2.1,e.2.2⟩⟩
  have he (i : U) (j : Site V N) : A (f i) j = B (f i) j := by
    have hn : (Local.restrict ω T).neighborFinset (f i) =
        (Local.restrict ω U).neighborFinset (f i) := by
      ext t
      rw [mem_neighborFinset,mem_neighborFinset,hadj]
    simp only [A,B,frozen,Matrix.sub_apply,adjMatrix_apply,diagonal_apply,complement,
      hadj,hn]
  have hz (i : U) (j : Site V N) (hj : j ∉ Set.range f) : B (f i) j = 0 := by
    have hne : f i ≠ j := fun he => hj ⟨i,he⟩
    have hna : ¬(Local.restrict ω U).Adj (f i) j := fun ha => hj ⟨⟨j,ha.2.1⟩,rfl⟩
    simp [B,frozen,adjMatrix_apply,hna,diagonal_apply,hne]
  have ht := (inverse_piece (A := A) hT hf (fun i j hj => (he i j).trans (hz i j hj))).2
  have hu := (inverse_piece (A := B) hU hf hz).2
  have hAB : A.submatrix f f = B.submatrix f f := by ext i j; exact he i (f j)
  rw [hAB,hu] at ht
  exact congrArg (fun M : Matrix U U ℂ => M ⟨x,hx⟩ ⟨y,hy⟩) ht.symm

end RandomLift.Local
