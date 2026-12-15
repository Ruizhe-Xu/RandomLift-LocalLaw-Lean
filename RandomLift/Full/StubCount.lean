import RandomLift.Full.LegalSlots

/-!
# Finite partition by oriented boundary counts

For every positive base edge one count is reserved for each direction.
Thus the set of groups and all their orientations are fixed before a
random completion, even when both orientations occur in the same collar.
-/

noncomputable section

open Finset
open scoped Classical

namespace RandomLift.Sampling

variable {V C : Type} [LinearOrder V] {H : SimpleGraph V} {N : ℕ}

abbrev StubCount (H : SimpleGraph V) (N : ℕ) :=
  PosEdge H × Bool → Fin (N+1)

abbrev StubCount.J (d : StubCount H N) (e : PosEdge H) :=
  Fin (d (e,false)).val ⊕ Fin (d (e,true)).val

def StubCount.dir (d : StubCount H N) (i : Groups d.J) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) i.2

theorem card_stubCount [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) :
    Fintype.card (StubCount H N) = (N+1)^(Fintype.card (PosEdge H) * 2) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

theorem card_stub_groups [Fintype V] [DecidableRel H.Adj] (d : StubCount H N) :
    Fintype.card (Groups d.J) =
      ∑ e, ((d (e,false)).val + (d (e,true)).val) := by
  simp only [Groups,StubCount.J,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin]

variable [DecidableRel H.Adj] {ω τ : Lift H N} {d : StubCount H N}

namespace Code

variable (p : Code H N C)

/-- Sheet numbers always refer to the initial site of the directed stub. -/
def stubSheets (ω : Lift H N) (i : PosEdge H × Bool) : Finset (Fin N) :=
  univ.filter fun a =>
    (if i.2 then ((i.1.1.2,a),i.1.1.1) else ((i.1.1.1,a),i.1.1.2)) ∈
      outgoing ω (p.region ω)

def counts (ω : Lift H N) : StubCount H N :=
  fun i => ⟨(p.stubSheets ω i).card, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using card_le_univ (p.stubSheets ω i))⟩

theorem counts_eq (h : Internal ω τ (p.region ω)) : p.counts τ = p.counts ω := by
  funext i
  apply Fin.ext
  simp only [counts,stubSheets,p.region_eq h,← h.outgoing_eq]

theorem counts_switch {K : Type} {J : PosEdge H → Type} {s : Slots J K N}
    {a : K} {r : Groups J → Bool} (h : Legal p a r ω s) (σ : Groups J → Equiv.Perm K) :
    p.counts (orientedSwitch ω s r σ) = p.counts ω :=
  p.counts_eq (h.internal σ)

theorem sheet_forward (e : PosEdge H) (a : Fin N) :
    a ∈ p.stubSheets ω (e,false) ↔
    (e.1.1,a) ∈ p.region ω ∧ (e.1.2,ω e a) ∉ p.region ω := by
  simp [stubSheets,outgoing,e.2.1,edgePerm_pos]

theorem sheet_reverse (e : PosEdge H) (a : Fin N) :
    a ∈ p.stubSheets ω (e,true) ↔
    (e.1.2,a) ∈ p.region ω ∧ (e.1.1,(ω e).symm a) ∉ p.region ω := by
  have he : edgePerm ω e.1.2 e.1.1 = (ω e).symm := by
    rw [edgePerm_reverse,edgePerm_pos]
  simp [stubSheets,outgoing,e.2.1.symm,he]

/-- The two oriented families of distinguished pairs embed in one and the
same matching. Disjointness follows from the inside/outside tests. -/
def stubLabel (ω : Lift H N) (e : PosEdge H) (j : (p.counts ω).J e) : Fin N :=
  Sum.elim (fun i => ((p.stubSheets ω (e,false)).equivFin.symm i).1)
    (fun i => (ω e).symm ((p.stubSheets ω (e,true)).equivFin.symm i).1) j

theorem stubLabel_injective (ω : Lift H N) (e : PosEdge H) :
    Function.Injective (p.stubLabel ω e) := by
  let f := (p.stubSheets ω (e,false)).equivFin.symm
  let g := (p.stubSheets ω (e,true)).equivFin.symm
  have hfg (i j) : (f i).1 ≠ (ω e).symm (g j).1 := by
    intro he
    have hi := ((p.sheet_forward e _).mp (f i).2).1
    have hj := ((p.sheet_reverse e _).mp (g j).2).2
    rw [he] at hi
    exact hj hi
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (f.injective (Subtype.ext he))
  · exact (hfg i j he).elim
  · exact (hfg j i he.symm).elim
  · exact congrArg Sum.inr (g.injective (Subtype.ext ((ω e).symm.injective he)))

/-- The integral bound is valid also when both directions occur. -/
theorem counts_add_le (ω : Lift H N) (e : PosEdge H) :
    (p.counts ω (e,false)).val + (p.counts ω (e,true)).val ≤ N := by
  simpa only [StubCount.J,Fintype.card_sum,Fintype.card_fin] using
    Fintype.card_le_of_injective (p.stubLabel ω e) (p.stubLabel_injective ω e)

def distinguished (ω : Lift H N) : Slots (p.counts ω).J Unit N :=
  fun e => ⟨fun j => p.stubLabel ω e j.1,fun _ _ he =>
    Prod.ext (p.stubLabel_injective ω e he) (Subsingleton.elim _ _)⟩

theorem distinguished_legal (ω : Lift H N) :
    Legal p () (p.counts ω).dir ω (p.distinguished ω) := by
  have he (i : Groups (p.counts ω).J) :
      origin ω (p.distinguished ω) (p.counts ω).dir (i,()) ∈ p.region ω ∧
      target ω (p.distinguished ω) (p.counts ω).dir (i,()) ∉ p.region ω := by
    obtain ⟨e,j | j⟩ := i
    · exact (p.sheet_forward e _).mp (((p.stubSheets ω (e,false)).equivFin.symm j).2)
    · simp only [origin,target,StubCount.dir,Sum.elim_inr,if_true,firstSite,secondSite,
        distinguished,Function.Embedding.coeFn_mk,stubLabel,Equiv.apply_symm_apply]
      exact (p.sheet_reverse e _).mp (((p.stubSheets ω (e,true)).equivFin.symm j).2)
  refine ⟨fun i _ => iff_of_true (he i).1 rfl,fun i _ => (he i).2,?_⟩
  ext z
  constructor
  · rintro ⟨⟨e,j | j⟩,rfl⟩
    · have h := ((p.stubSheets ω (e,false)).equivFin.symm j).2
      exact (mem_filter.mp h).2
    · have h := ((p.stubSheets ω (e,true)).equivFin.symm j).2
      simp only [stub,origin,target,StubCount.dir,Sum.elim_inr,if_true,firstSite,secondSite,
        distinguished,Function.Embedding.coeFn_mk,stubLabel,Equiv.apply_symm_apply]
      exact (mem_filter.mp h).2
  · obtain ⟨⟨i,a⟩,j⟩ := z
    intro hz
    have hij : H.Adj i j := hz.2.1
    rcases lt_or_gt_of_ne hij.ne with h | h
    · let e : PosEdge H := ⟨(i,j),hij,h⟩
      have ha : a ∈ p.stubSheets ω (e,false) := mem_filter.mpr ⟨mem_univ _,hz⟩
      refine ⟨⟨e,.inl ((p.stubSheets ω (e,false)).equivFin ⟨a,ha⟩)⟩,?_⟩
      simp [stub,origin,target,StubCount.dir,firstSite,secondSite,distinguished,stubLabel,e]
    · let e : PosEdge H := ⟨(j,i),hij.symm,h⟩
      have ha : a ∈ p.stubSheets ω (e,true) := mem_filter.mpr ⟨mem_univ _,hz⟩
      refine ⟨⟨e,.inr ((p.stubSheets ω (e,true)).equivFin ⟨a,ha⟩)⟩,?_⟩
      simp [stub,origin,target,StubCount.dir,firstSite,secondSite,distinguished,stubLabel,e]

theorem has_labels (h : p.counts ω = d) : ∃ s : Slots d.J Unit N, Legal p () d.dir ω s := by
  subst d
  exact ⟨p.distinguished ω,p.distinguished_legal ω⟩

variable [Fintype V]

/-- The finite stratum for a fixed choice of all group sizes. -/
def countClass (d : StubCount H N) : Finset (Lift H N) := univ.filter fun ω => p.counts ω = d

@[simp] theorem mem_countClass : ω ∈ p.countClass d ↔ p.counts ω = d := by
  simp [countClass]

theorem countClass_disjoint {d d' : StubCount H N} (hne : d ≠ d') :
    Disjoint (p.countClass d) (p.countClass d') := by
  apply disjoint_left.mpr
  intro ω hω hω'
  exact hne (((p.mem_countClass.mp hω).symm).trans (p.mem_countClass.mp hω'))

@[simp] theorem countClass_union (N : ℕ) (p : Code H N C) :
    univ.biUnion p.countClass = univ := by
  ext ω
  simp

end Code

omit [DecidableRel H.Adj] in
theorem stub_injective {K : Type} {J : PosEdge H → Type} (ω : Lift H N)
    (s : Slots J K N) (r : Groups J → Bool) (a : K) :
    Function.Injective (stub ω s r a) := by
  rintro ⟨e,j⟩ ⟨f,l⟩ he
  have hef : e = f := by
    have he1 := congrArg (fun x => x.1.1) he
    have he2 := congrArg Prod.snd he
    cases h1 : r ⟨e,j⟩ <;> cases h2 : r ⟨f,l⟩ <;>
      simp [stub,origin,target,firstSite,secondSite,h1,h2] at he1 he2
    · exact Subtype.ext (Prod.ext he1 he2)
    · exact ((not_lt_of_ge e.2.2.le) (by rw [he1,he2]; exact f.2.2)).elim
    · exact ((not_lt_of_ge e.2.2.le) (by rw [he1,he2]; exact f.2.2)).elim
    · exact Subtype.ext (Prod.ext he2 he1)
  subst f
  have hje : s e (j,a) = s e (l,a) := by
    cases h1 : r ⟨e,j⟩ <;> cases h2 : r ⟨e,l⟩ <;>
      simp [stub,origin,target,firstSite,secondSite,h1,h2,e.2.2.ne,e.2.2.ne'] at he
    · rw [he]
    · rw [he]
  have hj : j = l := congrArg Prod.fst ((s e).injective hje)
  rw [hj]

theorem Legal.card_outgoing {K : Type} {J : PosEdge H → Type} {p : Code H N C}
    [Fintype V] [∀ e, Fintype (J e)] {s : Slots J K N} {r : Groups J → Bool} {a : K}
    (h : Legal p a r ω s) :
    (outgoing ω (p.region ω)).ncard = Fintype.card (Groups J) := by
  rw [← h.allStubs,← Set.image_univ,Set.ncard_image_of_injective _ (stub_injective ω s r a),
    Set.ncard_univ,Nat.card_eq_fintype_card]

theorem Code.card_outgoing [Fintype V] (p : Code H N C) (ω : Lift H N) :
    (outgoing ω (p.region ω)).ncard = Fintype.card (Groups (p.counts ω).J) :=
  (p.distinguished_legal ω).card_outgoing

end RandomLift.Sampling
