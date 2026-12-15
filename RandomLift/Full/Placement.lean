import RandomLift.Full.BoundaryHeads
import RandomLift.Full.Selection
import RandomLift.Full.DrawParameters

/-!
# A switching chart instantiated by the legal slots

The interior is the actual collar. Exterior coordinates are either an old
boundary head, or one endpoint of a newly sampled donor. Sampling separation
and the unique-attachment property ensure that all coordinates are distinct.
-/

noncomputable section
open Finset SimpleGraph Matrix
open RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green.Chart

variable {V α C : Type} [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N R : ℕ} {J : PosEdge H → Type}
    {x y : Local.Site V N} {p : Code H N C} {a : α} {r : Groups J → Bool}
    {ω : Lift H N} {s : Slots J α N} {F : Finset (V × Fin N)}

abbrev Inside (p : Code H N C) (ω : Lift H N) := ↥(p.region ω)
abbrev Outside (J : PosEdge H → Type) (a : α) := Groups J ⊕ DonorIndex J a × Bool

theorem edge (ω : Lift H N) (s : Slots J α N) (r : Groups J → Bool) (i : Groups J) (a : α) :
    (liftGraph ω).Adj (origin ω s r (i,a)) (Sampling.target ω s r (i,a)) := by
  have hh : (liftGraph ω).Adj (firstSite s (i,a)) (secondSite ω s (i,a)) := by
    simp [liftGraph_adj,firstSite,secondSite,edgePerm_pos,i.1.2.1]
  cases hr : r i
  · simpa only [origin,Sampling.target,hr,Bool.false_eq_true,if_false] using hh
  · simpa only [origin,Sampling.target,hr,if_true] using hh.symm

theorem end_eq (ω : Lift H N) (s : Slots J α N) (r : Groups J → Bool) (a : α) (i : Groups J) :
    Core.endpoint ω (stub ω s r a i) = Sampling.target ω s r (i,a) :=
  Prod.ext rfl (edge ω s r i a).2

theorem outgoing_stub (h : Legal p a r ω s) (i : Groups J) :
    stub ω s r a i ∈ outgoing ω (p.region ω) := h.allStubs ▸ Set.mem_range_self _

theorem cover (h : Legal p a r ω s) {v w : V × Fin N}
    (hv : v ∈ p.region ω) (hw : w ∉ p.region ω) (ha : (liftGraph ω).Adj v w) :
    ∃ i, origin ω s r (i,a) = v ∧ Sampling.target ω s r (i,a) = w := by
  have he : Core.endpoint ω (v,w.1) = w := Prod.ext rfl ha.2
  have hm : (v,w.1) ∈ outgoing ω (p.region ω) :=
    ⟨hv,ha.1, fun hh => hw (he ▸ hh)⟩
  rw [← h.allStubs] at hm
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,(Prod.mk.inj hi).1,(end_eq ω s r a i).symm.trans
    ((congrArg (Core.endpoint ω) hi).trans he)⟩

def index (p : Code H N C) (a : α) (r : Groups J → Bool) (ω : Lift H N)
    (s : Slots J α N) : Outside J a ⊕ Inside p ω → V × Fin N :=
  Sum.elim (Sum.elim (fun i => Sampling.target ω s r (i,a))
    (Sampling.endpoint ω r a (raw a (origin ω s r)))) Subtype.val

theorem old_in_F (h : Legal p a r ω s)
    (hF : (F : Set (V × Fin N)) = collarSet ω (p.traceSet ω) (p.radius+1)) (i : Groups J) :
    Sampling.target ω s r (i,a) ∈ F := by
  change _ ∈ (F : Set (V × Fin N))
  rw [hF]
  exact Core.next_mem ((h.inside i a).mpr rfl) (edge ω s r i a)

theorem inside_F (hF : (F : Set _) = collarSet ω (p.traceSet ω) (p.radius+1)) :
    p.region ω ⊆ ↑F := by
  rw [hF]
  exact Core.collar_mono (Nat.le_succ _)

theorem injective [Fintype V] (h : Legal p a r ω s) (hu : Core.UniqueHeads ω (p.region ω))
    (hF : (F : Set _) = collarSet ω (p.traceSet ω) (p.radius+1))
    (hs : Separated ω R r a F (raw a (origin ω s r))) :
    Function.Injective (index p a r ω s) := by
  rintro ((i|i)|i) ((j|j)|j) he <;> simp only [index,Sum.elim_inl,Sum.elim_inr] at he
  · have hj : i = j := by
      apply stub_injective ω s r a
      apply hu.injective (outgoing_stub h i) (outgoing_stub h j)
      rw [end_eq,end_eq]
      exact he
    rw [hj]
  · exact (hs.outside j (he ▸ old_in_F h hF i)).elim
  · exact (h.outside i a (he.symm ▸ j.property)).elim
  · exact (hs.outside i (he.symm ▸ old_in_F h hF j)).elim
  · exact congrArg Sum.inl (congrArg Sum.inr (hs.distinct he))
  · exact (hs.outside i (he.symm ▸ inside_F hF j.property)).elim
  · exact (h.outside j a (he ▸ i.property)).elim
  · exact (hs.outside j (he ▸ inside_F hF i.property)).elim
  · exact congrArg Sum.inr (Subtype.ext he)

def tail (h : Legal p a r ω s) (i : Groups J) : Inside p ω :=
  ⟨_,(h.inside i a).mpr rfl⟩

variable [DecidableEq α]
def pin (a : α) (v : Groups J × α) : Outside J a :=
  if hv : v.2 = a then .inl v.1 else .inr ((v.1,⟨v.2,hv⟩),true)

def originIndex (h : Legal p a r ω s) (v : Groups J × α) : Outside J a ⊕ Inside p ω :=
  if hv : v.2 = a then .inr (tail h v.1) else .inl (.inr ((v.1,⟨v.2,hv⟩),false))

omit [DecidableRel H.Adj] in
theorem pin_injective (a : α) : Function.Injective (pin (J := J) a) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  by_cases hk : k = a <;> by_cases hl : l = a <;>
    simp [pin,hk,hl] at he
  · simp [he,hk,hl]
  · exact Prod.ext he.1 he.2

theorem originIndex_iff (h : Legal p a r ω s) (i : Groups J) (k : α) (c : Inside p ω) :
    originIndex h (i,k) = .inr c ↔ k = a ∧ tail h i = c := by
  by_cases hk : k = a <;> simp [originIndex,hk]

theorem origins (h : Legal p a r ω s) : origin ω s r = index p a r ω s ∘ originIndex h := by
  funext ⟨i,k⟩
  by_cases hk : k = a
  · subst k; simp [index,originIndex,tail]
  · simp [index,originIndex,hk,endpoint_slot]

theorem targets (p : Code H N C) (a : α) (r : Groups J → Bool) (ω : Lift H N)
    (s : Slots J α N) :
    Sampling.target ω s r = index p a r ω s ∘ Boundary.target (pin a) 1 := by
  funext ⟨i,k⟩
  by_cases hk : k = a
  · subst k; simp [index,Boundary.target,pin]
  · simp [index,Boundary.target,pin,hk,endpoint_slot]

omit [DecidableEq α] in
theorem closed (h : Legal p a r ω s) (i : Inside p ω) (l : V × Fin N)
    (hl : l ∉ Set.range (index p a r ω s)) : ¬(liftGraph ω).Adj i.val l := by
  intro he
  have hn : l ∉ p.region ω := fun hm => hl ⟨.inr ⟨_,hm⟩,rfl⟩
  obtain ⟨j,_,hj⟩ := cover h i.property hn he
  exact hl ⟨.inl (.inl j),hj⟩

variable [Fintype V] [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)] [Fintype α]

omit [∀ e, DecidableEq (J e)] in
theorem boundary (h : Legal p a r ω s) (hi : Function.Injective (index p a r ω s))
    (i : Inside p ω) (j : Outside J a) :
    adjacency ω i.val (index p a r ω s (.inl j)) =
      activated (originIndex h) (pin a) 1 (.inr i) (.inl j) := by
  have hm : index p a r ω s (.inl j) ∉ p.region ω := by
    intro hh
    exact Sum.inl_ne_inr (hi (a₁ := .inl j) (a₂ := .inr ⟨_,hh⟩) rfl)
  have he : pin (J := J) a ∘ pick a 1 = Sum.inl := by
    funext k
    simp [pin,pick]
  change _ = (activated (originIndex h) (pin a) 1).toBlocks₂₁ i j
  rw [(cross_block (originIndex_iff h) (g := pin a) 1).2.1, he, Matrix.mul_apply,
    adjacency,adjMatrix_apply]
  simp only [Matrix.transpose_apply,inc_entry]
  split_ifs with hadj
  · obtain ⟨k,hk₁,hk₂⟩ := cover h i.property hm hadj
    have htail : i = tail h k := Subtype.ext hk₁.symm
    have hj : j = .inl k := Sum.inl.inj
      (hi (show index p a r ω s (.inl j) = index p a r ω s (.inl (.inl k)) from hk₂.symm))
    simp [hj,htail]
  · symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i = tail h k
    · have hj : j ≠ .inl k := by
        rintro rfl
        rw [hk] at hadj
        exact hadj (edge ω s r k a)
      simp [hj]
    · simp [hk]

/-- All coordinates of the old-site chart, built from the concrete legal draw. -/
def chart (h : Legal p a r ω s) (hx : x ∈ p.region ω) (hy : y ∈ p.region ω)
    (hu : Core.UniqueHeads ω (p.region ω))
    (hF : (F : Set _) = collarSet ω (p.traceSet ω) (p.radius+1))
    (hs : Separated ω R r a F (raw a (origin ω s r))) :
    Sites (Inside p ω) (Outside J a) ω s r x y where
  a := a
  f := index p a r ω s
  inj := injective h hu hF hs
  u := ⟨x,hx⟩
  t := ⟨y,hy⟩
  start := rfl
  finish := rfl
  g := pin a
  pinInj := pin_injective a
  tail := tail h
  v := originIndex h
  hv := originIndex_iff h
  origins := origins h
  targets := targets p a r ω s
  closed := closed h
  boundary := boundary h (injective h hu hF hs)


def arrange (I K D : Type) : ((I ⊕ K) ⊕ D) ≃ (I ⊕ D) ⊕ K where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr k) => .inr k
    | .inr d => .inl (.inr d)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr d) => .inr d
    | .inr k => .inl (.inr k)
  left_inv := by rintro ((i|k)|d) <;> rfl
  right_inv := by rintro ((i|d)|k) <;> rfl

variable (h : Legal p a r ω s) (hx : x ∈ p.region ω) (hy : y ∈ p.region ω)
    (hu : Core.UniqueHeads ω (p.region ω))
    (hF : (F : Set _) = collarSet ω (p.traceSet ω) (p.radius+1))
    (hs : Separated ω R r a F (raw a (origin ω s r)))

omit [∀ e, DecidableEq (J e)] in
theorem partition : (chart h hx hy hu hF hs).Partition := by
  let P := chart h hx hy hu hF hs
  let e := arrange (Groups J) (Inside p ω) (DonorIndex J a × Bool)
  have he : Sum.elim P.shell P.donor = e := by
    funext u
    rcases u with (i | i) | ⟨⟨j,k⟩,b⟩
    · change Sum.inl (pin (J := J) a (i,a)) = (Sum.inl (Sum.inl i) : Outside J a ⊕ Inside p ω)
      simp [pin]
    · rfl
    · change (if b then .inl (pin (J := J) a (j,k.val)) else originIndex h (j,k.val)) =
        (Sum.inl (Sum.inr ((j,k),b)) : Outside J a ⊕ Inside p ω)
      have hk : k.val ≠ a := k.property
      cases b <;> simp [pin,originIndex,hk]
  change Function.Bijective (Sum.elim P.shell P.donor)
  rw [he]
  exact e.bijective

omit [∀ e, DecidableEq (J e)] in
theorem enumerate :
    ∃ e : ↥F ≃ Groups J ⊕ Inside p ω,
      ∀ i, (chart h hx hy hu hF hs).f ((chart h hx hy hu hF hs).shell (e i)) = i.val := by
  let P := chart h hx hy hu hF hs
  have ho (i : Groups J) : P.f (P.shell (.inl i)) = Sampling.target ω s r (i,a) := by
    change index p a r ω s (.inl (pin (J := J) a (i,a))) = _
    simp [pin,index]
  have hm (i : Groups J ⊕ Inside p ω) : P.f (P.shell i) ∈ F := by
    rcases i with i | i
    · rw [ho]
      exact old_in_F h hF i
    · exact inside_F hF i.property
  let g : Groups J ⊕ Inside p ω → ↥F := fun i => ⟨_,hm i⟩
  have hb : Function.Bijective g := by
    constructor
    · intro i j he
      exact P.shell_injective (P.inj (congrArg Subtype.val he))
    · rintro ⟨v,hv⟩
      change v ∈ (F : Set (V × Fin N)) at hv
      rw [hF, Core.shell] at hv
      rcases hv with hv | ⟨u,hu,rfl⟩
      · exact ⟨.inr ⟨v,hv⟩,rfl⟩
      · change u ∈ outgoing ω (p.region ω) at hu
        rw [← h.allStubs] at hu
        obtain ⟨i,rfl⟩ := hu
        exact ⟨.inl i,Subtype.ext ((ho i).trans (end_eq ω s r a i).symm)⟩
  let e := Equiv.ofBijective g hb
  exact ⟨e.symm,fun i => congrArg Subtype.val (e.apply_symm_apply i)⟩

end RandomLift.Green.Chart
end
