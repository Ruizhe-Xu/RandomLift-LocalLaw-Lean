import RandomLift.Full.Completions
import RandomLift.Blocks

/-!
# Exact adjacency update for simultaneous multi-type switches

Oppositely directed groups over the same unoriented type are included.
Repeated endpoints across different base types are allowed. The key of
a directed positive slot consists of its tail and the type of its head.
-/

noncomputable section
open Finset Matrix SimpleGraph RandomLift.Blocks
namespace RandomLift.Sampling

variable {V K : Type*} [LinearOrder V] {H : SimpleGraph V} {N : ℕ}
    {J : PosEdge H → Type*}

abbrev Groups (J : PosEdge H → Type*) := Σ e, J e

def firstSite (s : Slots J K N) (p : Groups J × K) : V × Fin N :=
  (p.1.1.1.1,s p.1.1 (p.1.2,p.2))

def secondSite (ω : Lift H N) (s : Slots J K N) (p : Groups J × K) : V × Fin N :=
  (p.1.1.1.2,ω p.1.1 (s p.1.1 (p.1.2,p.2)))

def origin (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool) (p : Groups J × K) :=
  if r p.1 then secondSite ω s p else firstSite s p

def target (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool) (p : Groups J × K) :=
  if r p.1 then firstSite s p else secondSite ω s p

def targetPerm (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) (p : Groups J × K) :=
  target ω s r (p.1,σ p.1 p.2)

def orientedSwitch (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) : Lift H N :=
  switch ω s fun e j => if r ⟨e,j⟩ then (σ ⟨e,j⟩).symm else σ ⟨e,j⟩

private def key (s : Slots J K N) (p : Groups J × K) := (firstSite s p,p.1.1.1.2)

private theorem key_injective (s : Slots J K N) : Function.Injective (key s) := by
  rintro ⟨⟨e,j⟩,k⟩ ⟨⟨f,l⟩,m⟩ h
  simp only [key,firstSite,Prod.mk.injEq] at h
  have he : e = f := Subtype.ext (Prod.ext h.1.1 h.2)
  subst f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((s e).injective h.1.2)
  rfl

private theorem key_lt (s : Slots J K N) {x y : V × Fin N}
    (h : (x,y.1) ∈ Set.range (key s)) : x.1 < y.1 := by
  obtain ⟨p,hp⟩ := h
  rw [← (Prod.mk.inj hp).1,← (Prod.mk.inj hp).2]
  exact p.1.1.2.2

open scoped Classical
variable [Fintype V] [DecidableRel H.Adj] [Fintype K] [∀ e, Fintype (J e)]

private theorem positive_entry (ω : Lift H N) (s : Slots J K N) (x y : V × Fin N) :
    (inc (firstSite s) * (inc (secondSite ω s))ᵀ) x y =
      if (x,y.1) ∈ Set.range (key s) then adjacency ω x y else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,inc_entry]
  have hzero (p : Groups J × K) (hp : key s p ≠ (x,y.1)) :
      (if x = firstSite s p then (1:ℂ) else 0) * (if y = secondSite ω s p then 1 else 0) = 0 := by
    by_cases hx : x = firstSite s p
    · have hy : y ≠ secondSite ω s p := by
        intro he
        exact hp (Prod.ext hx.symm (congrArg Prod.fst he.symm))
      rw [if_neg hy,mul_zero]
    · rw [if_neg hx,zero_mul]
  split_ifs with h
  · obtain ⟨p,hp⟩ := h
    rw [sum_eq_single p]
    · obtain ⟨hx,hy⟩ := Prod.mk.inj hp
      rw [← hx,if_pos rfl,one_mul]
      obtain ⟨b,c⟩ := y
      change p.1.1.1.2 = b at hy
      subst b
      rw [adjacency,adjMatrix_apply]
      unfold firstSite secondSite
      simp [liftGraph_adj,edgePerm_pos,p.1.1.2.1,eq_comm]
    · exact fun q _ hq => hzero q fun he => hq (key_injective s (he.trans hp.symm))
    · simp
  · exact sum_eq_zero fun p _ => hzero p (fun hp => h ⟨p,hp⟩)

private def edgeSum {I : Type*} [Fintype I] (v w : I → V × Fin N) :=
  inc v * (inc w)ᵀ + inc w * (inc v)ᵀ

private theorem edgeSum_entry (ω : Lift H N) (s : Slots J K N) (x y : V × Fin N) :
    edgeSum (firstSite s) (secondSite ω s) x y =
      if (x,y.1) ∈ Set.range (key s) ∨ (y,x.1) ∈ Set.range (key s) then
        adjacency ω x y else 0 := by
  classical
  have rev : (inc (secondSite ω s) * (inc (firstSite s))ᵀ) x y =
      (inc (firstSite s) * (inc (secondSite ω s))ᵀ) y x := by
    change (inc (secondSite ω s) * (inc (firstSite s))ᵀ)ᵀ y x = _
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [edgeSum,Matrix.add_apply,rev,positive_entry,positive_entry,(adjacency_symm ω).apply y x]
  split_ifs with h k l <;> try simp_all only [add_zero,zero_add]
  all_goals first | tauto | exact False.elim (lt_asymm (key_lt s h) (key_lt s k))


omit [Fintype V] [Fintype K] [∀ e, Fintype (J e)] in
private theorem retained_aux (ω τ : Lift H N) (s : Slots J K N) (h : Restores ω s τ)
    {x y : V × Fin N} (hx : (x,y.1) ∉ Set.range (key s)) (hxy : x.1 < y.1)
    (ha : H.Adj x.1 y.1) : adjacency τ x y = adjacency ω x y := by
  let e : PosEdge H := ⟨(x.1,y.1),ha,hxy⟩
  have hn : x.2 ∉ Set.range (s e) := by
    rintro ⟨⟨j,k⟩,he⟩
    exact hx ⟨(⟨e,j⟩,k),Prod.ext (Prod.ext rfl he) rfl⟩
  have he : edgePerm τ x.1 y.1 x.2 = edgePerm ω x.1 y.1 x.2 := by
    change edgePerm τ e.1.1 e.1.2 x.2 = edgePerm ω e.1.1 e.1.2 x.2
    rw [edgePerm_pos,edgePerm_pos,h.1 e _ hn]
  simp [adjacency,liftGraph_adj,he]

private theorem retained (ω τ : Lift H N) (s : Slots J K N) (h : Restores ω s τ) :
    adjacency τ - edgeSum (firstSite s) (secondSite τ s) =
      adjacency ω - edgeSum (firstSite s) (secondSite ω s) := by
  ext x y
  simp only [Matrix.sub_apply,edgeSum_entry]
  split_ifs with hxy
  · simp
  · rw [sub_zero,sub_zero]
    by_cases ha : H.Adj x.1 y.1
    · rcases lt_or_gt_of_ne ha.ne with hlt|hlt
      · exact retained_aux ω τ s h (not_or.mp hxy).1 hlt ha
      · rw [(adjacency_symm τ).apply y x,(adjacency_symm ω).apply y x]
        exact retained_aux ω τ s h (not_or.mp hxy).2 hlt ha.symm
    · simp [adjacency,liftGraph_adj,ha]

private theorem oriented_edges (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) :
    edgeSum (origin ω s r) (targetPerm ω s r σ) =
      edgeSum (firstSite s) (secondSite (orientedSwitch ω s r σ) s) := by
  let reindex := Equiv.prodCongrRight fun i => if r i then σ i else Equiv.refl K
  ext x y
  simp only [edgeSum,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,inc_entry,
    ← sum_add_distrib]
  refine sum_equiv reindex (fun _ => by simp) ?_
  rintro ⟨⟨e,j⟩,k⟩ _
  have he : reindex (⟨e,j⟩,k) = (⟨e,j⟩,if r ⟨e,j⟩ then σ ⟨e,j⟩ k else k) := by
    cases hr : r ⟨e,j⟩ <;> simp [reindex,Equiv.prodCongrRight_apply,hr]
  rw [he]
  cases hr : r ⟨e,j⟩ <;>
    simp [origin,targetPerm,target,firstSite,secondSite,orientedSwitch,switch_slot,hr,add_comm]

private theorem original_edges (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool) :
    edgeSum (origin ω s r) (target ω s r) = edgeSum (firstSite s) (secondSite ω s) := by
  ext x y
  simp only [edgeSum,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,inc_entry,
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases hr : r p.1 <;> simp [origin,target,hr,add_comm]

/-- S.xi for simultaneous switches on actual labeled lifts. -/
theorem adjacency_switch (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) :
    adjacency (orientedSwitch ω s r σ) = adjacency ω -
      (inc (origin ω s r) * (inc (target ω s r))ᵀ +
       inc (target ω s r) * (inc (origin ω s r))ᵀ -
       (inc (origin ω s r) * (inc (targetPerm ω s r σ))ᵀ +
        inc (targetPerm ω s r σ) * (inc (origin ω s r))ᵀ)) := by
  change _ = _ - (edgeSum _ _ - edgeSum _ _)
  rw [oriented_edges,original_edges,sub_sub_eq_add_sub,add_comm,add_sub_assoc,add_comm,
    ← retained ω (orientedSwitch ω s r σ) s (switch_restores _ _ _),sub_add_cancel]

end RandomLift.Sampling

