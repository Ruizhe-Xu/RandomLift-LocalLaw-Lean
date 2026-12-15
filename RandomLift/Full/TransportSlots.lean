import RandomLift.Full.ArrayFiber

/-!
# Transport and recovery of ordered collar slots

A reversed group must be reordered on the positive side after switching.
This is the unique reordering that keeps its prescribed initial sites.
-/

noncomputable section
open Finset
namespace RandomLift.Sampling

variable {V K : Type} [LinearOrder V] {H : SimpleGraph V} {N : ℕ}
  {J : PosEdge H → Type}

/-- Reindex only the reversed groups on the positive side. -/
def reslot (s : Slots J K N) (r : Groups J → Bool) (σ : Groups J → Equiv.Perm K) :
    Slots J K N :=
  fun e => reorder (s e) (fun j => if r ⟨e,j⟩ then σ ⟨e,j⟩ else Equiv.refl K)

theorem origin_reslot (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) :
    origin (orientedSwitch ω s r σ) (reslot s r σ) r = origin ω s r := by
  funext p
  obtain ⟨⟨e,j⟩,k⟩ := p
  cases hr : r ⟨e,j⟩ <;>
    simp [origin,firstSite,secondSite,reslot,reorder,Equiv.prodCongrRight_apply,
      orientedSwitch,switch_slot,hr]

theorem target_reslot (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) :
    target (orientedSwitch ω s r σ) (reslot s r σ) r = targetPerm ω s r σ := by
  funext p
  obtain ⟨⟨e,j⟩,k⟩ := p
  cases hr : r ⟨e,j⟩ <;>
    simp [target,targetPerm,firstSite,secondSite,reslot,reorder,Equiv.prodCongrRight_apply,
      orientedSwitch,switch_slot,hr]

theorem origin_injective (ω : Lift H N) (r : Groups J → Bool) :
    Function.Injective (fun s : Slots J K N => origin ω s r) := by
  intro s t h
  funext e
  apply Function.Embedding.ext
  rintro ⟨j,k⟩
  have he := congrFun h (⟨e,j⟩,k)
  cases hr : r ⟨e,j⟩ <;> simpa [origin,firstSite,secondSite,hr] using he

theorem restores_reorder (s : Slots J K N) (π : ∀ e, J e → Equiv.Perm K)
    (ω τ : Lift H N) :
    Restores ω (fun e => reorder (s e) (π e)) τ ↔ Restores ω s τ := by
  have hr (e : PosEdge H) : Set.range (reorder (s e) (π e)) = Set.range (s e) := by
    ext a
    constructor
    · rintro ⟨⟨j,k⟩,rfl⟩
      exact ⟨(j,π e j k),rfl⟩
    · rintro ⟨⟨j,k⟩,rfl⟩
      refine ⟨(j,(π e j).symm k),?_⟩
      change s e (j,π e j ((π e j).symm k)) = _
      rw [Equiv.apply_symm_apply]
  unfold Restores
  simp_rw [hr]
  apply and_congr_right
  intro _
  constructor
  · intro h e j k
    obtain ⟨l,hl⟩ := h e j ((π e j).symm k)
    refine ⟨π e j l,?_⟩
    change τ e (s e (j,π e j ((π e j).symm k))) = _ at hl
    rw [Equiv.apply_symm_apply] at hl
    exact hl
  · intro h e j k
    obtain ⟨l,hl⟩ := h e j (π e j k)
    refine ⟨(π e j).symm l,?_⟩
    change _ = ω e (s e (j,π e j ((π e j).symm l)))
    rw [Equiv.apply_symm_apply]
    exact hl

variable [Fintype V] [DecidableRel H.Adj] [Finite K]

theorem erased_reslot (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    (σ : Groups J → Equiv.Perm K) :
    erased (reslot s r σ) (orientedSwitch ω s r σ) = erased s ω := by
  have h : Restores ω s (orientedSwitch ω s r σ) := switch_restores _ _ _
  refine Eq.trans ?_ (erased_eq_iff.mpr h)
  ext τ
  rw [mem_erased,mem_erased]
  unfold reslot
  exact restores_reorder _ _ _ _

omit [Fintype V] [DecidableRel H.Adj] in
theorem oriented_surjective (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool)
    {τ : Lift H N} (h : Restores ω s τ) : ∃ σ, orientedSwitch ω s r σ = τ := by
  obtain ⟨π,hπ⟩ := (completionEquiv ω s).surjective ⟨τ,h⟩
  let σ : Groups J → Equiv.Perm K := fun i =>
    if r i then (π i.1 i.2).symm else π i.1 i.2
  have hh : (fun e j => if r ⟨e,j⟩ then (σ ⟨e,j⟩).symm else σ ⟨e,j⟩) = π := by
    funext e j
    cases hr : r ⟨e,j⟩ <;> simp [σ,hr]
  refine ⟨σ,?_⟩
  rw [orientedSwitch,hh]
  exact congrArg Subtype.val hπ

end RandomLift.Sampling


namespace RandomLift.Green

open RandomLift.Sampling Matrix RandomLift.Blocks

variable {V K : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {J : PosEdge H → Type} {I A : Lift H N → Type}

/-- Recoverability follows from physical transport of each ordered legal
array and its unique representation by the graph and the slot labels. -/
theorem recovers_of_transport [Finite K]
    (D : ∀ ω, Finset (I ω → A ω)) (slots : Arrays D → Slots J K N)
    (r : Arrays D → Groups J → Bool)
    (transport : ∀ x σ, ∃ y : Arrays D, y.1 = orientedSwitch x.1 (slots x) (r x) σ ∧
      slots y = reslot (slots x) (r x) σ ∧ r y = r x)
    (inj : ∀ x y, x.1 = y.1 → slots x = slots y → r x = r y → x = y) :
    Recovers D slots r := by
  intro x τ hτ
  obtain ⟨σ,rfl⟩ := oriented_surjective x.1 (slots x) (r x) hτ
  obtain ⟨y,hy,hsy,hry⟩ := transport x σ
  have her : arrayErase D slots r y = arrayErase D slots r x := by
    unfold arrayErase
    rw [hry,hsy,hy,origin_reslot,erased_reslot]
  refine ⟨y,⟨hy,her⟩,?_⟩
  rintro z ⟨hz,hez⟩
  have he := hez.trans her.symm
  have hr : r z = r y := congrArg Prod.fst he
  have hg := hz.trans hy.symm
  have ho : origin z.1 (slots z) (r z) = origin y.1 (slots y) (r y) :=
    congrArg (fun t => t.2.1) he
  rw [hr,hg] at ho
  exact inj z y hg (origin_injective y.1 (r y) ho) hr

private theorem incidence_mass {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f g : κ → ι) :
    ∑ x, ∑ y, ‖(inc f * (inc g)ᵀ) x y‖ ≤ (Fintype.card κ : ℝ) := by
  have hs (x : ι) : (∑ y, ‖(inc f * (inc g)ᵀ) x y‖) ≤ ∑ k, ‖inc f x k‖ := by
    calc
      _ ≤ ∑ y, ∑ k, ‖inc f x k * inc g y k‖ := by
        refine sum_le_sum fun y _ => ?_
        rw [Matrix.mul_apply]
        exact norm_sum_le _ _
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        simp [inc_entry,mul_ite,ite_mul,apply_ite norm]
  refine (sum_le_sum (fun x _ => hs x)).trans_eq ?_
  rw [sum_comm]
  simp [inc_entry,apply_ite norm]

/-- The total cost of the simultaneous switch is at most four oriented
incidences per slot. Endpoint repetitions do not increase this bound. -/
theorem switch_edit [Fintype K] [∀ e, Fintype (J e)]
    (ω : Lift H N) (s : Slots J K N) (r : Groups J → Bool) (σ : Perms (Groups J) K) :
    editMass (adjacency ω) (adjacency (orientedSwitch ω s r σ)) ≤
      4 * (Fintype.card (Groups J) : ℝ) * Fintype.card K := by
  let f := origin ω s r
  let g := target ω s r
  let g' := targetPerm ω s r σ
  let M := fun (u v : Groups J × K → V × Fin N) => inc u * (inc v)ᵀ
  rw [editMass,adjacency_switch,sub_sub_cancel]
  calc
    _ ≤ ∑ x, ∑ y, ((‖M f g x y‖ + ‖M g f x y‖) +
        (‖M f g' x y‖ + ‖M g' f x y‖)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [Matrix.sub_apply,Matrix.add_apply,Matrix.add_apply]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ _ := by
      simp only [sum_add_distrib]
      have h := add_le_add (add_le_add (incidence_mass f g) (incidence_mass g f))
        (add_le_add (incidence_mass f g') (incidence_mass g' f))
      rw [Fintype.card_prod,Nat.cast_mul] at h
      refine h.trans_eq ?_
      ring

end RandomLift.Green

