import RandomLift.Full.Placement
import RandomLift.Full.EnclosedGeometry
import RandomLift.Full.Interior
import RandomLift.Full.Incidence

/-! The geometric hypotheses of propagation on the actual accepted chart. -/
noncomputable section
open Finset SimpleGraph RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green.Chart

variable {V α C : Type} [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N R d ℓ : ℕ} {J : PosEdge H → Type}
    {x y : Local.Site V N} {p : Code H N C} {a : α} {r : Groups J → Bool}
    {ω : Lift H N} {s : Slots J α N} {F : Finset (V × Fin N)}

theorem far (h : Legal p a r ω s) {G : SimpleGraph (V × Fin N)} (hg : G ≤ liftGraph ω)
    (hx : x ∈ p.traceSet ω) (j : Groups J) (hr : G.Reachable x (origin ω s r (j,a))) :
    p.radius ≤ G.dist x (origin ω s r (j,a)) := by
  by_contra! hlt
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
  have hm : origin ω s r (j,a) ∈ ball (liftGraph ω) x w.length :=
    mem_ball_iff_walk.mpr ⟨w.mapLe hg,by simp⟩
  have hb := ball_trans hm (adjacent_mem_ball (Or.inr (edge ω s r j a)))
  exact h.outside j a ⟨x,hx,ball_mono _ _ (by omega) hb⟩

variable [Fintype V] [∀ e, Fintype (J e)] [Fintype α] [DecidableEq α]
    (h : Legal p a r ω s) (hx : x ∈ p.region ω) (hy : y ∈ p.region ω)
    (hu : Core.UniqueHeads ω (p.region ω))
    (hF : (F : Set _) = collarSet ω (p.traceSet ω) (p.radius+1))
    (hs : Separated ω R r a F (raw a (origin ω s r)))

theorem core_range :
    Set.range (chart h hx hy hu hF hs).core = p.region ω := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact j.property
  · exact fun hi => ⟨⟨_,hi⟩,rfl⟩

theorem interior (he : Core.Enclosed ω d p.radius (p.traceSet ω))
    (hx' : x ∈ p.traceSet ω) (hy' : y ∈ p.traceSet ω) :
    let P := chart h hx hy hu hF hs
    P.Interior P.inside (6*d) p.radius := by
  let P := chart h hx hy hu hF hs
  have hi : ∀ i j, P.inside.Adj i j ↔
      i ∈ p.region ω ∧ j ∈ p.region ω ∧ (liftGraph ω).Adj i j := by
    intro i j
    change (i ∈ Set.range P.core ∧ j ∈ Set.range P.core ∧ (liftGraph ω).Adj i j) ↔ _
    rw [show Set.range P.core = p.region ω from core_range h hx hy hu hF hs]
  have hg : P.inside ≤ liftGraph ω := fun _ _ h => h.2.2
  obtain ⟨hd,hc⟩ := he.geometry hi
  exact ⟨hg,P.inside_core,fun _ _ h => h.2.1,
    fun q hq i => legal_incidence h hi q hq i.val i.property,
    far h hg hx',far h hg hy',hd,hc⟩

omit [∀ e, Fintype (J e)] [Fintype α] [DecidableEq α] in
theorem centers (ω : Lift H N) (x y : V × Fin N) (ℓ : ℕ) (k : Core.Index H d) :
    x ∈ (Core.code x y ℓ k).traceSet ω ∧ y ∈ (Core.code x y ℓ k).traceSet ω := by
  rw [Core.trace_pair]
  exact ⟨Or.inl (liftWalk ω _ _).2.start_mem_support,Or.inr (liftWalk ω _ _).2.start_mem_support⟩

/-- A fixed accepted array yields a chart carrying both the block partition
and the propagation premises. The enlarged frozen set is enumerated with its
distinguished heads first. -/
theorem accepted_chart [∀ e, DecidableEq (J e)] {z : ℂ} (D : DrawParameters p a r ω z)
    (hf : (D.F : Set _) = collarSet ω (p.traceSet ω) (p.radius+1))
    (ha : raw a (origin ω s r) ∈ D.tests.A)
    (he : Core.Enclosed ω d p.radius (p.traceSet ω))
    (hx' : x ∈ p.traceSet ω) (hy' : y ∈ p.traceSet ω) (hl : Legal p a r ω s) :
    ∃ P : Sites (Inside p ω) (Outside J a) ω s r x y,
      P.a = a ∧ P.Partition ∧ Set.range P.core = p.region ω ∧
      P.Interior P.inside (6*d) p.radius ∧
      ∃ e : ↥D.F ≃ Groups J ⊕ Inside p ω, ∀ i, P.f (P.shell (e i)) = i.val := by
  have hx₀ : x ∈ p.region ω := Core.sub_collar ω _ _ hx'
  have hy₀ : y ∈ p.region ω := Core.sub_collar ω _ _ hy'
  have hu₀ : Core.UniqueHeads ω (p.region ω) := he.unique
  have hs₀ := (D.accept ha).1
  exact ⟨chart hl hx₀ hy₀ hu₀ hf hs₀,rfl,partition hl hx₀ hy₀ hu₀ hf hs₀,
    core_range hl hx₀ hy₀ hu₀ hf hs₀,interior hl hx₀ hy₀ hu₀ hf hs₀ he hx' hy',
    enumerate hl hx₀ hy₀ hu₀ hf hs₀⟩

end RandomLift.Green.Chart
end
