import RandomLift.Full.TransportSlots

/-!
# A concrete ordered collar experiment

Each family is indexed by its distinguished slot, the ordered donor
slots, and a direction per group. The slots on any one positive edge are
disjoint by construction. The array records the prescribed initial sites.
Switching gives a new legal array with the same record of the erasure.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace RandomLift.Sampling

variable {V K C : Type} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {J : PosEdge H → Type} {ω τ : Lift H N} {s : Slots J K N}
  {r : Groups J → Bool} {a : K}

/-- Prescribed base walks and their starting sheets. -/
structure Code (H : SimpleGraph V) (N : ℕ) (C : Type) where
  start : C → V
  stop : C → V
  walk : ∀ c, H.Walk (start c) (stop c)
  sheet : C → Fin N
  radius : ℕ

def Code.traceSet (p : Code H N C) (ω : Lift H N) : Set (V × Fin N) :=
  {x | ∃ c, x ∈ (liftWalk ω (p.walk c) (p.sheet c)).2.support}

def Code.region (p : Code H N C) (ω : Lift H N) :=
  collarSet ω (p.traceSet ω) p.radius

theorem Code.trace_eq (p : Code H N C) (h : Internal ω τ (p.region ω)) :
    p.traceSet τ = p.traceSet ω := by
  ext x
  refine exists_congr fun c => ?_
  have hs : ∀ y ∈ (liftWalk ω (p.walk c) (p.sheet c)).2.support, y ∈ p.region ω :=
    fun y hy => ⟨y,⟨c,hy⟩,center_mem_ball _ _ _⟩
  rw [h.trace _ _ hs]

theorem Code.region_eq (p : Code H N C) (h : Internal ω τ (p.region ω)) :
    p.region τ = p.region ω := by
  rw [region,p.trace_eq h]
  exact h.collar_eq

/-- The ordered stub code, without any terminal vertex label. -/
def stub (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool) (a : K) (i : Groups J) :=
  (origin ω s r (i,a),(target ω s r (i,a)).1)

/-- Every outgoing pair is used. The only occupied initial sites in the
collar are the distinguished ones. All terminal sites lie outside. -/
structure Legal (p : Code H N C) (a : K) (r : Groups J → Bool) (ω : Lift H N)
    (s : Slots J K N) : Prop where
  inside : ∀ i k, origin ω s r (i,k) ∈ p.region ω ↔ k = a
  outside : ∀ i k, target ω s r (i,k) ∉ p.region ω
  allStubs : Set.range (stub ω s r a) = outgoing ω (p.region ω)

variable {p : Code H N C}

theorem Legal.exterior (h : Legal p a r ω s) : ExteriorSide ω s (p.region ω) := by
  intro e j
  cases hr : r ⟨e,j⟩
  · right
    intro k
    simpa [target,secondSite,hr] using h.outside ⟨e,j⟩ k
  · left
    intro k
    simpa [target,firstSite,hr] using h.outside ⟨e,j⟩ k

theorem Legal.internal (h : Legal p a r ω s) (σ : Groups J → Equiv.Perm K) :
    Internal ω (orientedSwitch ω s r σ) (p.region ω) :=
  (switch_restores _ _ _).internal h.exterior

omit [DecidableRel H.Adj] in
theorem stub_reslot (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool) (a : K)
    (σ : Groups J → Equiv.Perm K) :
    stub (orientedSwitch ω s r σ) (reslot s r σ) r a = stub ω s r a := by
  funext i
  rw [stub,stub,origin_reslot,target_reslot]
  cases h : r i <;> simp [targetPerm,target,firstSite,secondSite,h]

/-- All ordered donor conditions survive an arbitrary completion. -/
theorem Legal.transport (h : Legal p a r ω s) (σ : Groups J → Equiv.Perm K) :
    Legal p a r (orientedSwitch ω s r σ) (reslot s r σ) := by
  have hi := h.internal σ
  have he := p.region_eq hi
  constructor
  · intro i k
    rw [origin_reslot,he]
    exact h.inside _ _
  · intro i k
    rw [target_reslot,he]
    exact h.outside _ _
  · rw [stub_reslot,he,← hi.outgoing_eq]
    exact h.allStubs

variable [Fintype V]

/-- Number of outside edges, in the prescribed positive orientation. -/
def Code.poolSize (p : Code H N C) (ω : Lift H N) (e : PosEdge H) : ℕ :=
  (pool ω e.1.1 e.1.2 (p.region ω).toFinset).card

theorem Legal.pool_invariant (h : Legal p a r ω s) (hr : Restores ω s τ)
    (e : PosEdge H) : p.poolSize ω e = p.poolSize τ e := by
  have hi := hr.internal h.exterior
  rw [Code.poolSize,Code.poolSize,p.region_eq hi]
  exact Internal.pool_card e.2.1 _ (by simpa using hi)

variable [Fintype K] [∀ e, Fintype (J e)]

/-- Ordered-array weight, one reciprocal descending factorial per type. -/
def Code.arrayWeight (p : Code H N C) (a : K) (_r : Groups J → Bool) (ω : Lift H N) : ℝ :=
  ∏ e, (((p.poolSize ω e).descFactorial
    (Fintype.card (J e) * ((univ.erase a).card)) : ℝ)⁻¹)

theorem Legal.weight_invariant (h : Legal p a r ω s) (hr : Restores ω s τ) :
    p.arrayWeight a r ω = p.arrayWeight a r τ := by
  unfold Code.arrayWeight
  exact prod_congr rfl (fun e _ => by rw [h.pool_invariant hr e])

/-- The actual ordered sample records initial sites in their prescribed
orientations. Illegal arrays need not have a completion chart. -/
def legalArrays (p : Code H N C) (a : K) (r : Groups J → Bool) (ω : Lift H N) :
    Finset (Groups J × K → V × Fin N) :=
  (univ.filter (Legal p a r ω)).image fun s => origin ω s r

theorem legalArrays_spec (x : Green.Arrays (legalArrays p a r)) :
    ∃ s, Legal p a r x.1 s ∧ origin x.1 s r = x.2.val := by
  obtain ⟨s,hs,he⟩ := mem_image.mp x.2.property
  exact ⟨s,(mem_filter.mp hs).2,he⟩

def legalSlots (p : Code H N C) (a : K) (r : Groups J → Bool)
    (x : Green.Arrays (legalArrays p a r)) : Slots J K N :=
  Classical.choose (legalArrays_spec x)

theorem legalSlots_spec (x : Green.Arrays (legalArrays p a r)) :
    Legal p a r x.1 (legalSlots p a r x) ∧ origin x.1 (legalSlots p a r x) r = x.2.val :=
  Classical.choose_spec (legalArrays_spec x)


/-- S.collar, recovery is proved for the legal ordered experiment. -/
theorem legal_recovers (p : Code H N C) (a : K) (r : Groups J → Bool) :
    Green.Recovers (legalArrays p a r) (legalSlots p a r) (fun _ => r) := by
  apply Green.recovers_of_transport
  · intro x σ
    let s := legalSlots p a r x
    let τ := orientedSwitch x.1 s r σ
    let t := reslot s r σ
    have ht : Legal p a r τ t := (legalSlots_spec x).1.transport σ
    have hm : origin τ t r ∈ legalArrays p a r τ :=
      mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
    let y : Green.Arrays (legalArrays p a r) := ⟨τ,⟨_,hm⟩⟩
    exact ⟨y,rfl,origin_injective τ r (legalSlots_spec y).2,rfl⟩
  · rintro ⟨ω,u⟩ ⟨τ,v⟩ he hs _
    change ω = τ at he
    subst τ
    have hu := (legalSlots_spec (p := p) (a := a) (r := r) ⟨ω,u⟩).2
    have hv := (legalSlots_spec (p := p) (a := a) (r := r) ⟨ω,v⟩).2
    rw [hs] at hu
    have huv : u = v := Subtype.ext (hu.symm.trans hv)
    subst v
    rfl

/-- The erasure class of any successful array has constant ordered weight. -/
theorem arrayWeight_eq (x y : Green.Arrays (legalArrays p a r))
    (he : Green.arrayErase (legalArrays p a r) (legalSlots p a r) (fun _ => r) x =
      Green.arrayErase (legalArrays p a r) (legalSlots p a r) (fun _ => r) y) :
    p.arrayWeight a r x.1 = p.arrayWeight a r y.1 := by
  have h : erased (legalSlots p a r x) x.1 = erased (legalSlots p a r y) y.1 :=
    congrArg (fun t => t.2.2) he
  have hr : Restores x.1 (legalSlots p a r x) y.1 := by
    apply mem_erased.mp
    rw [h]
    exact mem_erased.mpr (Restores.refl _ _)
  exact (legalSlots_spec x).1.weight_invariant hr

/-- The concrete chart of an arbitrary ordered collar sample. -/
def legalFiber (x : Green.Arrays (legalArrays p a r)) :=
  Green.arrayFiber (legalArrays p a r) (legalSlots p a r) (fun _ => r) (legal_recovers p a r) x

theorem legalFiber_apply (x : Green.Arrays (legalArrays p a r)) (σ : Groups J → Equiv.Perm K) :
    (legalFiber x σ).val.1 = orientedSwitch x.1 (legalSlots p a r x) r σ :=
  Green.arrayFiber_apply (legalArrays p a r) (legalSlots p a r) (fun _ => r) (legal_recovers p a r) x σ

end RandomLift.Sampling

