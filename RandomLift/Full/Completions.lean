import RandomLift.Full.Protocol

/-!
# Simultaneous switchings on labeled lifts

For each positive edge of the base graph the marked slots have distinct
initial sheets. Groups specified in reverse orientation use the inverse
permutation of their slots. The retained information records each terminal
set and the complementary matching. No test of a good graph enters it.
-/

noncomputable section
open Finset SimpleGraph
namespace RandomLift.Sampling

variable {V K : Type*} [LinearOrder V] {H : SimpleGraph V}
    {N : ℕ} {J : PosEdge H → Type*}

/-- Slot injections, separated by the unoriented base type. -/
abbrev Slots (J : PosEdge H → Type*) (K : Type*) (N : ℕ) :=
  ∀ e, J e × K ↪ Fin N

/-- An actual lift obtained by a family of independent permutations. -/
def switch (ω : Lift H N) (s : Slots J K N) (σ : ∀ e, J e → Equiv.Perm K) :
    Lift H N := by
  classical
  exact fun e => ω e * Equiv.Perm.extendDomain (Equiv.prodCongrRight (σ e))
    (Equiv.ofInjective _ (s e).injective)

theorem switch_slot (ω : Lift H N) (s : Slots J K N) (σ : ∀ e, J e → Equiv.Perm K)
    (e : PosEdge H) (j : J e) (k : K) :
    switch ω s σ e (s e (j,k)) = ω e (s e (j,σ e j k)) := by
  classical
  unfold switch
  rw [Equiv.Perm.mul_apply]
  exact congrArg (ω e) (Equiv.Perm.extendDomain_apply_image (Equiv.prodCongrRight (σ e))
    (Equiv.ofInjective _ (s e).injective) (j,k))

theorem switch_unmarked (ω : Lift H N) (s : Slots J K N) (σ : ∀ e, J e → Equiv.Perm K)
    (e : PosEdge H) {a : Fin N} (ha : a ∉ Set.range (s e)) :
    switch ω s σ e a = ω e a := by
  classical
  unfold switch
  rw [Equiv.Perm.mul_apply,Equiv.Perm.extendDomain_apply_not_subtype _ _ ha]

theorem switch_injective (ω : Lift H N) (s : Slots J K N) :
    Function.Injective (switch ω s) := by
  intro σ ρ he
  funext e j
  ext k
  have h := congrArg (fun τ : Lift H N => τ e (s e (j,k))) he
  dsimp only at h
  rw [switch_slot,switch_slot] at h
  exact (Prod.mk.inj ((s e).injective ((ω e).injective h))).2

/-- The old unmarked images and the terminal sets of the marked groups
are fixed. Membership is sufficient by injectivity and finiteness. -/
def Restores (ω : Lift H N) (s : Slots J K N) (τ : Lift H N) : Prop :=
  (∀ e a, a ∉ Set.range (s e) → τ e a = ω e a) ∧
  (∀ e j k, ∃ l, τ e (s e (j,k)) = ω e (s e (j,l)))

theorem switch_restores (ω : Lift H N) (s : Slots J K N) (σ : ∀ e, J e → Equiv.Perm K) :
    Restores ω s (switch ω s σ) :=
  ⟨fun e _ h => switch_unmarked _ _ _ e h,fun e j k => ⟨σ e j k,switch_slot _ _ _ _ _ _⟩⟩

/-- S.complete, including the complementary matching, on the actual
product of the permutations defining a labeled lift. -/
def completionEquiv [Finite K] (ω : Lift H N) (s : Slots J K N) :
    (∀ e, J e → Equiv.Perm K) ≃ {τ : Lift H N // Restores ω s τ} := by
  refine Equiv.ofBijective (fun σ => ⟨switch ω s σ,switch_restores _ _ _⟩) ⟨?_,?_⟩
  · intro σ ρ h
    exact switch_injective ω s (congrArg Subtype.val h)
  · rintro ⟨τ,hu,hm⟩
    choose f hf using (show ∀ e j k, ∃ l, τ e (s e (j,k)) = ω e (s e (j,l)) from hm)
    have hi (e : PosEdge H) (j : J e) : Function.Injective (f e j) := by
      intro k l h
      have he := (hf e j k).trans ((congrArg (fun a => ω e (s e (j,a))) h).trans
        (hf e j l).symm)
      exact (Prod.mk.inj ((s e).injective ((τ e).injective he))).2
    let σ := fun e j => Equiv.ofBijective (f e j) (Finite.injective_iff_bijective.mp (hi e j))
    refine ⟨σ,Subtype.ext ?_⟩
    change switch ω s σ = τ
    funext e
    apply Equiv.ext; intro a
    by_cases ha : a ∈ Set.range (s e)
    · obtain ⟨⟨j,k⟩,rfl⟩ := ha
      rw [switch_slot]
      exact (hf e j k).symm
    · exact (switch_unmarked _ _ _ _ ha).trans (hu _ _ ha).symm

@[simp] theorem completionEquiv_apply [Finite K] (ω : Lift H N) (s : Slots J K N)
    (σ : ∀ e, J e → Equiv.Perm K) :
    (completionEquiv ω s σ).val = switch ω s σ := rfl

/-- Each group has one side entirely outside the retained collar. The
choice of this side can vary even within one unoriented base type. -/
def ExteriorSide (ω : Lift H N) (s : Slots J K N) (T : Set (V × Fin N)) : Prop :=
  ∀ e j, (∀ k, (e.1.1,s e (j,k)) ∉ T) ∨ (∀ k, (e.1.2,ω e (s e (j,k))) ∉ T)

variable {ω τ : Lift H N} {s : Slots J K N} {T : Set (V × Fin N)}


theorem Restores.positive (hr : Restores ω s τ) (hext : ExteriorSide ω s T)
    (e : PosEdge H) (a b : Fin N) (ha : (e.1.1,a) ∈ T) (hb : (e.1.2,b) ∈ T) :
    ω e a = b ↔ τ e a = b := by
  by_cases h : a ∈ Set.range (s e)
  · obtain ⟨⟨j,k⟩,rfl⟩ := h
    have hout := (hext e j).resolve_left (fun h => h k ha)
    obtain ⟨l,hl⟩ := hr.2 e j k
    rw [hl]
    constructor
    · intro h
      exact False.elim (hout k (h.symm ▸ hb))
    · intro h
      exact False.elim (hout l (h.symm ▸ hb))
  · rw [hr.1 _ _ h]

theorem Restores.internal [DecidableRel H.Adj] (hr : Restores ω s τ) (hext : ExteriorSide ω s T) :
    Internal ω τ T := by
  have step {i j : V} (h : H.Adj i j) (hlt : i < j) {a b : Fin N}
      (ha : (i,a) ∈ T) (hb : (j,b) ∈ T) :
      (liftGraph ω).Adj (i,a) (j,b) ↔ (liftGraph τ).Adj (i,a) (j,b) := by
    let e : PosEdge H := ⟨(i,j),h,hlt⟩
    change H.Adj i j ∧ edgePerm ω e.1.1 e.1.2 a = b ↔
      H.Adj i j ∧ edgePerm τ e.1.1 e.1.2 a = b
    rw [edgePerm_pos,edgePerm_pos,hr.positive hext e a b ha hb]
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb
  by_cases h : H.Adj i j
  · rcases lt_or_gt_of_ne h.ne with hij|hji
    · exact step h hij ha hb
    · exact ⟨fun he => ((step h.symm hji hb ha).mp he.symm).symm,
        fun he => ((step h.symm hji hb ha).mpr he.symm).symm⟩
  · simp [liftGraph_adj,h]


theorem Restores.refl (ω : Lift H N) (s : Slots J K N) : Restores ω s ω :=
  ⟨fun _ _ _ => rfl, fun _ _ k => ⟨k,rfl⟩⟩

theorem Restores.trans {ρ : Lift H N} (h : Restores ω s τ) (k : Restores τ s ρ) :
    Restores ω s ρ := by
  refine ⟨fun e a ha => (k.1 e a ha).trans (h.1 e a ha),?_⟩
  intro e j i
  obtain ⟨l,hl⟩ := k.2 e j i
  obtain ⟨u,hu⟩ := h.2 e j l
  exact ⟨u,hl.trans hu⟩

theorem Restores.symm [Finite K] (h : Restores ω s τ) : Restores τ s ω := by
  obtain ⟨σ,hσ⟩ := (completionEquiv ω s).surjective ⟨τ,h⟩
  have he : switch ω s σ = τ := congrArg Subtype.val hσ
  refine ⟨fun e a ha => (h.1 e a ha).symm,?_⟩
  intro e j i
  refine ⟨(σ e j).symm i,?_⟩
  rw [← he,switch_slot,Equiv.apply_symm_apply]

variable [Fintype V] [DecidableRel H.Adj]

/-- Canonical record of an erasure, identified with its class of completions. -/
def erased (s : Slots J K N) (ω : Lift H N) : Finset (Lift H N) := by
  classical
  exact univ.filter (Restores ω s)

@[simp] theorem mem_erased : τ ∈ erased s ω ↔ Restores ω s τ := by
  classical
  simp [erased]

theorem erased_eq_iff [Finite K] : erased s τ = erased s ω ↔ Restores ω s τ := by
  constructor
  · intro h
    exact mem_erased.mp (h ▸ (mem_erased.mpr (Restores.refl τ s)))
  · intro h
    ext ρ
    simp only [mem_erased]
    exact ⟨fun k => h.trans k,fun k => h.symm.trans k⟩

/-- Flatten the groups to a single permutation index type, for use with
the finite probability estimate. -/
def completionFiber [Finite K] (ω : Lift H N) (s : Slots J K N) :
    ((Σ e, J e) → Equiv.Perm K) ≃ ↥(fiber (erased s) (erased s ω) univ) :=
  (Equiv.piCurry (fun e (_ : J e) => Equiv.Perm K)).trans
    ((completionEquiv ω s).trans (Equiv.subtypeEquivRight fun τ => by
      simp only [mem_fiber,mem_univ,true_and,erased_eq_iff]))

@[simp] theorem completionFiber_apply [Finite K] (ω : Lift H N) (s : Slots J K N)
    (σ : (Σ e, J e) → Equiv.Perm K) :
    (completionFiber ω s σ).val = switch ω s (fun e j => σ ⟨e,j⟩) := rfl

/-- The exact multiplicity from the flattened permutation chart. -/
theorem erased_card [Fintype K] [DecidableEq K] [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    (ω : Lift H N) (s : Slots J K N) :
    (fiber (erased s) (erased s ω) univ).card =
      (Fintype.card K).factorial ^ Fintype.card (Σ e, J e) := by
  have h := Fintype.card_congr (completionFiber ω s)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_perm] at h
  exact h.symm

end RandomLift.Sampling

