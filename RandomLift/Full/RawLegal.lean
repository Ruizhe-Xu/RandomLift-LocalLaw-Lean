import RandomLift.Full.RawDraw

/-!
# Matching the raw donor experiment to ordered legal arrays

The coordinates of a raw draw are initial sheets in the direction of the
group. Convert each to its initial sheet in positive orientation before
checking the pool and testing collisions. No sampling probability or
invariance hypothesis is needed in the identification.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace RandomLift.Sampling

variable {V K C : Type} [LinearOrder V] {H : SimpleGraph V} {N : ℕ}
  {J : PosEdge H → Type} {r : Groups J → Bool} {ω : Lift H N} {a : K}

/-- Exchange directions on a reversed base edge. -/
def positiveSheet (ω : Lift H N) (r : Groups J → Bool) (i : Groups J) : Equiv.Perm (Fin N) :=
  if r i then (ω i.1).symm else Equiv.refl _

def rawSite (r : Groups J → Bool) (i : Groups J) (b : Fin N) : V × Fin N :=
  (if r i then i.1.1.2 else i.1.1.1,b)

def rawNeighbor (ω : Lift H N) (r : Groups J → Bool) (i : Groups J) (b : Fin N) : V × Fin N :=
  if r i then (i.1.1.1,(ω i.1).symm b) else (i.1.1.2,ω i.1 b)

theorem rawSite_origin (s : Slots J K N) (i : Groups J) (k : K) :
    rawSite r i (origin ω s r (i,k)).2 = origin ω s r (i,k) := by
  cases hr : r i <;> simp [rawSite,origin,firstSite,secondSite,hr]

theorem rawNeighbor_target (s : Slots J K N) (i : Groups J) (k : K) :
    rawNeighbor ω r i (origin ω s r (i,k)).2 = target ω s r (i,k) := by
  cases hr : r i <;> simp [rawNeighbor,origin,target,firstSite,secondSite,hr]

theorem positive_origin (s : Slots J K N) (i : Groups J) (k : K) :
    positiveSheet ω r i (origin ω s r (i,k)).2 = s i.1 (i.2,k) := by
  cases hr : r i <;> simp [positiveSheet,origin,firstSite,secondSite,hr]

variable [DecidableRel H.Adj] {p : Code H N C}

def donorSheet (ω : Lift H N) (r : Groups J → Bool) (x : DonorIndex J a → Fin N)
    (e : PosEdge H) (z : J e × {k : K // k ≠ a}) :=
  positiveSheet ω r ⟨e,z.1⟩ (x (⟨e,z.1⟩,z.2))

/-- G.draw, exact legal raw event over the independent initial sheets. -/
structure RawLegal (p : Code H N C) (a : K) (r : Groups J → Bool) (ω : Lift H N)
    (x : DonorIndex J a → Fin N) : Prop where
  site : ∀ i, rawSite r i.1 (x i) ∉ p.region ω
  neighbor : ∀ i, rawNeighbor ω r i.1 (x i) ∉ p.region ω
  distinct : ∀ e, Function.Injective (donorSheet ω r x e)

theorem Legal.rawLegal {s : Slots J K N} (h : Legal p a r ω s) :
    RawLegal p a r ω (raw a (origin ω s r)) := by
  constructor
  · rintro ⟨i,k⟩
    rw [raw,rawSite_origin,h.inside]
    exact k.property
  · rintro ⟨i,k⟩
    rw [raw,rawNeighbor_target]
    exact h.outside _ _
  · intro e
    rintro ⟨j,k⟩ ⟨l,m⟩ he
    simp only [donorSheet,raw,positive_origin] at he
    have hh := Prod.mk.inj ((s e).injective he)
    exact Prod.ext hh.1 (Subtype.ext hh.2)

theorem RawLegal.avoids {x : DonorIndex J a → Fin N} (h : RawLegal p a r ω x)
    (e : PosEdge H) (j : J e) (k : {k : K // k ≠ a}) :
    (e.1.1,donorSheet ω r x e (j,k)) ∉ p.region ω ∧
    (e.1.2,ω e (donorSheet ω r x e (j,k))) ∉ p.region ω := by
  have hs := h.site (⟨e,j⟩,k)
  have hn := h.neighbor (⟨e,j⟩,k)
  cases hr : r ⟨e,j⟩ <;>
    simp [donorSheet,positiveSheet,rawSite,rawNeighbor,hr] at hs hn ⊢ <;> exact ⟨by assumption,by assumption⟩

theorem RawLegal.extend {x : DonorIndex J a → Fin N} (h : RawLegal p a r ω x)
    {s : Slots J Unit N} (hs : Legal p () r ω s) :
    ∃ t : Slots J K N, Legal p a r ω t ∧ raw a (origin ω t r) = x := by
  let f (e : PosEdge H) (z : J e × K) := if hk : z.2 = a then s e (z.1,())
      else donorSheet ω r x e (z.1,⟨z.2,hk⟩)
  have hd (e : PosEdge H) (j l : J e) (k : {k : K // k ≠ a}) :
      s e (j,()) ≠ donorSheet ω r x e (l,k) := by
    intro he
    have hsite := (hs.inside ⟨e,j⟩ ()).mpr rfl
    have hn := h.avoids e l k
    cases hr : r ⟨e,j⟩
    · apply hn.1
      simpa [origin,firstSite,hr,he] using hsite
    · apply hn.2
      simpa [origin,secondSite,hr,he] using hsite
  have hi (e : PosEdge H) : Function.Injective (f e) := by
    rintro ⟨j,k⟩ ⟨l,m⟩ he
    dsimp only [f] at he
    split_ifs at he with hk hm hm
    · exact Prod.ext (Prod.mk.inj ((s e).injective he)).1 (hk.trans hm.symm)
    · exact False.elim (hd _ _ _ _ he)
    · exact False.elim (hd _ _ _ _ he.symm)
    · have hh := Prod.mk.inj (h.distinct e he)
      exact Prod.ext hh.1 (congrArg Subtype.val hh.2)
  let t : Slots J K N := fun e => ⟨f e,hi e⟩
  have ho (i : Groups J) : origin ω t r (i,a) = origin ω s r (i,()) := by
    simp [origin,firstSite,secondSite,t,f]
  have hw (i : Groups J) : target ω t r (i,a) = target ω s r (i,()) := by
    simp [target,firstSite,secondSite,t,f]
  have he (i : Groups J) (k : {k : K // k ≠ a}) :
      (origin ω t r (i,k.val)).2 = x (i,k) := by
    apply (positiveSheet ω r i).injective
    rw [positive_origin]
    simp [t,f,k.property,donorSheet]
  refine ⟨t,⟨?_,?_,?_⟩,?_⟩
  · intro i k
    by_cases hk : k = a
    · subst k
      rw [ho,hs.inside]
      simp
    · have hh := h.site (i,⟨k,hk⟩)
      rw [← he,rawSite_origin] at hh
      exact iff_of_false hh hk
  · intro i k
    by_cases hk : k = a
    · subst k
      rw [hw]
      exact hs.outside _ _
    · have hh := h.neighbor (i,⟨k,hk⟩)
      rw [← he,rawNeighbor_target] at hh
      exact hh
  · have hstub : stub ω t r a = stub ω s r () := by funext i; rw [stub,stub,ho,hw]
    rw [hstub,hs.allStubs]
  · funext i
    exact he i.1 i.2

variable [Fintype V] [Fintype K] [DecidableEq K] [∀ e, Fintype (J e)]

theorem raw_legal_eq [∀ e, DecidableEq (J e)] (p : Code H N C) (a : K) (r : Groups J → Bool) (ω : Lift H N)
    (h : ∃ s : Slots J Unit N, Legal p () r ω s) :
    (univ.filter (RawLegal p a r ω)) = (legalArrays p a r ω).image (raw a) := by
  ext x
  obtain ⟨s,hs⟩ := h
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := ((mem_filter.mp hx).2).extend hs
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2 |>.rawLegal⟩

end RandomLift.Sampling

