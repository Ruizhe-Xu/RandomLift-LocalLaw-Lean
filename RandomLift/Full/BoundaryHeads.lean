import RandomLift.Full.Ambient
import RandomLift.Full.Attachment
import RandomLift.Full.StubPositive

/-!
# The boundary of a two-centre collar

The attachment theorem on an ambient ball makes the slot head map injective
and rules out edges within its image. Its image is exactly the next layer
of the collar. All statements refer to actual lifted sites.
-/

noncomputable section
open SimpleGraph
open scoped Classical
namespace RandomLift.Sampling.Core

variable {V : Type} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r ℓ : ℕ} {x y a b : V × Fin N} {ω : Lift H N}
    {S T U : Set (V × Fin N)}

theorem next_mem (hx : x ∈ collarSet ω S ℓ) (ha : (liftGraph ω).Adj x a) :
    a ∈ collarSet ω S (ℓ+1) := by
  obtain ⟨v,hv,hvx⟩ := hx
  exact ⟨v,hv,ball_trans hvx (adjacent_mem_ball (Or.inr ha))⟩

theorem collar_union (ω : Lift H N) (S T : Set (V × Fin N)) (ℓ : ℕ) :
    collarSet ω (S ∪ T) ℓ = collarSet ω S ℓ ∪ collarSet ω T ℓ := by
  ext u
  constructor
  · rintro ⟨v,hv,hu⟩
    exact hv.imp (fun h => ⟨v,h,hu⟩) (fun h => ⟨v,h,hu⟩)
  · rintro (⟨v,hv,hu⟩ | ⟨v,hv,hu⟩)
    · exact ⟨v,Or.inl hv,hu⟩
    · exact ⟨v,Or.inr hv,hu⟩

/-- Two boundary edges with equal or adjacent heads coincide. -/
def UniqueHeads (ω : Lift H N) (U : Set (V × Fin N)) : Prop :=
  ∀ ⦃x y a b⦄, x ∈ U → y ∈ U → a ∉ U → b ∉ U →
    (liftGraph ω).Adj x a → (liftGraph ω).Adj y b →
    (a = b ∨ (liftGraph ω).Adj a b) → x = y ∧ a = b

theorem Ambient.unique (h : Ambient ω r ℓ S) :
    UniqueHeads ω (collarSet ω S ℓ) := by
  intro x y a b hx hy ha hb hxa hyb hab
  obtain ⟨K,_,hK,_,hm,hu,hconn,hcy⟩ := h.enclosed_collar (i := ℓ) (Nat.le_succ _)
  let W := inside K (collarSet ω S ℓ)
  let x' : W := ⟨⟨x,hu hx⟩,hx⟩
  let y' : W := ⟨⟨y,hu hy⟩,hy⟩
  let a' : ↥(Wᶜ) := ⟨⟨a,hm _ (next_mem hx hxa) (center_mem_ball ..)⟩,ha⟩
  let b' : ↥(Wᶜ) := ⟨⟨b,hm _ (next_mem hy hyb) (center_mem_ball ..)⟩,hb⟩
  have hr : (((liftGraph ω).induce K).induce Wᶜ).Reachable a' b' := by
    rcases hab with hab | hab
    · have he : a' = b' := Subtype.ext (Subtype.ext hab)
      rw [he]
    · exact (show (((liftGraph ω).induce K).induce Wᶜ).Adj a' b' from hab).reachable
  obtain ⟨he₁,he₂⟩ := attachment hK hconn hcy (u := x') (v := y') (a := a') (b := b') hxa hyb hr
  exact ⟨congrArg (fun z : W => z.val.val) he₁,congrArg (fun z : ↥(Wᶜ) => z.val.val) he₂⟩

theorem Enclosed.unique (h : Enclosed ω r ℓ S) :
    UniqueHeads ω (collarSet ω S ℓ) := by
  rcases h with h | ⟨A,B,rfl,hA,hB,hs⟩
  · exact h.unique
  rw [collar_union]
  intro x y a b hx hy ha hb hxa hyb hab
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA.unique hx hy (fun hh => ha (Or.inl hh)) (fun hh => hb (Or.inl hh)) hxa hyb hab
  · exact (hs a (next_mem hx hxa) b (next_mem hy hyb)
      (ball_mono _ _ (by omega) (adjacent_mem_ball hab))).elim
  · exact (hs b (next_mem hy hyb) a (next_mem hx hxa)
      (ball_mono _ _ (by omega) (ball_symm (adjacent_mem_ball hab)))).elim
  · exact hB.unique hx hy (fun hh => ha (Or.inr hh)) (fun hh => hb (Or.inr hh)) hxa hyb hab

def endpoint (ω : Lift H N) (s : (V × Fin N) × V) : V × Fin N :=
  (s.2,edgePerm ω s.1.1 s.2 s.1.2)

theorem endpoint_adj {p : (V × Fin N) × V} (hp : p ∈ outgoing ω U) :
    (liftGraph ω).Adj p.1 (endpoint ω p) := ⟨hp.2.1,rfl⟩

theorem UniqueHeads.injective (h : UniqueHeads ω U) :
    Set.InjOn (endpoint ω) (outgoing ω U) := by
  intro p hp q hq he
  have hu := h hp.1 hq.1 hp.2.2 hq.2.2 (endpoint_adj hp) (endpoint_adj hq) (Or.inl he)
  exact Prod.ext hu.1 (congrArg Prod.fst he)

theorem UniqueHeads.independent (h : UniqueHeads ω U)
    {p q : (V × Fin N) × V} (hp : p ∈ outgoing ω U) (hq : q ∈ outgoing ω U) :
    ¬ (liftGraph ω).Adj (endpoint ω p) (endpoint ω q) := by
  intro hadj
  exact hadj.ne (h hp.1 hq.1 hp.2.2 hq.2.2 (endpoint_adj hp) (endpoint_adj hq)
    (Or.inr hadj)).2

theorem UniqueHeads.neighbor (h : UniqueHeads ω U)
    {p : (V × Fin N) × V} (hp : p ∈ outgoing ω U) {v : V × Fin N} (hv : v ∈ U) :
    (liftGraph ω).Adj v (endpoint ω p) ↔ v = p.1 :=
  ⟨fun ha => (h hv hp.1 hp.2.2 hp.2.2 ha (endpoint_adj hp) (Or.inl rfl)).1,
    fun he => he.symm ▸ endpoint_adj hp⟩

theorem shell (ω : Lift H N) (S : Set (V × Fin N)) (ℓ : ℕ) :
    collarSet ω S (ℓ+1) = collarSet ω S ℓ ∪ endpoint ω '' outgoing ω (collarSet ω S ℓ) := by
  ext y
  constructor
  · rintro ⟨x,hx,hy⟩
    by_cases h : y ∈ collarSet ω S ℓ
    · exact Or.inl h
    obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp (ball_symm hy)
    cases p with
    | nil => exact Or.inl ⟨_,hx,center_mem_ball ..⟩
    | @cons y z x a p =>
      have hz : z ∈ collarSet ω S ℓ :=
        ⟨x,hx,ball_symm (mem_ball_iff_walk.mpr ⟨p,by simpa using hp⟩)⟩
      have he : endpoint ω (z,y.1) = y := Prod.ext rfl a.symm.2
      exact Or.inr ⟨(z,y.1),⟨hz,a.symm.1,fun ha => h (he ▸ ha)⟩,he⟩
  · rintro (hy | ⟨p,hp,rfl⟩)
    · exact collar_mono (Nat.le_succ _) hy
    · exact next_mem hp.1 (endpoint_adj hp)

theorem shell_disjoint (ω : Lift H N) (U : Set (V × Fin N)) :
    Disjoint U (endpoint ω '' outgoing ω U) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨p,hp,rfl⟩
  exact hp.2.2 h

/-- Every exterior component in an ambient ball is a tree, with one
attaching edge. This works simultaneously for the collar and its enlargement. -/
theorem Ambient.trees (h : Ambient ω r ℓ S) {i : ℕ} (hi : i ≤ ℓ+1) :
    let G := liftGraph ω
    let U := collarSet ω S i
    ∃ K, (G.induce K).Connected ∧ AtMostOneCycle (G.induce K) ∧
      (∀ a b : K, (G.induce K).dist a b ≤ 24*r) ∧
      (∀ v ∈ collarSet ω S (ℓ+1), ball G v r ⊆ K) ∧ U ⊆ K ∧
      ((G.induce K).induce (inside K U)ᶜ).IsAcyclic ∧
      ∀ a : ↥((inside K U)ᶜ), ∃! e : (inside K U) × ↥((inside K U)ᶜ),
        (G.induce K).Adj e.1 e.2 ∧ ((G.induce K).induce (inside K U)ᶜ).Reachable a e.2 := by
  obtain ⟨K,hc,hK,hd,hm,hs,hu,hcy⟩ := h.enclosed_collar hi
  exact ⟨K,hc,hK,hd,hm,hs,outside_acyclic hK hcy,unique_attachment hc hK hu hcy⟩

variable [Fintype V]

theorem Enclosed.size (h : Enclosed ω r ℓ S) :
    (collarSet ω S ℓ).ncard + (outgoing ω (collarSet ω S ℓ)).ncard =
      (collarSet ω S (ℓ+1)).ncard := by
  rw [shell,Set.ncard_union_eq (shell_disjoint ..), Set.ncard_image_of_injOn h.unique.injective]

theorem trace_independent (ω : Lift H N) (x y : V × Fin N) (k : Index H r) (i j : ℕ) :
    (code x y i k).traceSet ω = (code x y j k).traceSet ω := rfl

/-- The actual number of distinguished slots is the cardinality of
the next distance layer. The bound holds for all enclosed codes. -/
theorem code_size {k : Index H r} (h : Enclosed ω r ℓ ((code x y ℓ k).traceSet ω))
    (hd : 3 ≤ H.maxDegree) :
    let p := code x y ℓ k
    (p.region ω).ncard + Fintype.card (Groups (p.counts ω).J) ≤
      (100*r+2) * ((H.maxDegree+1) * (H.maxDegree-1)^(ℓ+1)) := by
  dsimp only
  rw [← Code.card_outgoing]
  apply h.size.le.trans
  rw [Set.ncard_eq_toFinset_card']
  exact collar_bound x y (ℓ+1) k ω hd

end RandomLift.Sampling.Core
end
