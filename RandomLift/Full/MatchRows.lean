import RandomLift.Full.MatchedPins
import RandomLift.Full.Separation

/-!
# The rows of the simultaneous ideal matching

The source of each donor is in the exterior. Moving only the target
coordinates gives a bijection from isolated pins plus ordered pairs
to the exterior indices. Both its support and all coefficients are derived
from the endpoint maps.
-/
noncomputable section
open Matrix Finset RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm
namespace RandomLift.Green.Sites
variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Local.Site V N} {P : Sites κ ν ω s r x y}

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem exterior_source (P : Sites κ ν ω s r x y) (i : DonorIndex J P.a) :
    ∃ l : ν, P.v (i.1,i.2.val) = .inl l := by
  cases he : P.v (i.1,i.2.val) with
  | inl l => exact ⟨l,rfl⟩
  | inr k => exact (i.2.property ((P.hv _ _ _).mp he).1).elim

def src (P : Sites κ ν ω s r x y) (i : DonorIndex J P.a) : ν :=
  Classical.choose (P.exterior_source i)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem src_spec (P : Sites κ ν ω s r x y) (i : DonorIndex J P.a) :
    P.v (i.1,i.2.val) = .inl (P.src i) :=
  Classical.choose_spec (P.exterior_source i)

def dst (P : Sites κ ν ω s r x y) (σ : Perms (Groups J) α) (i : Groups J × α) :=
  P.g (i.1,σ i.1 i.2)

def attached (P : Sites κ ν ω s r x y) (σ : Perms (Groups J) α)
    (i : DonorIndex J P.a × Bool) :=
  if i.2 then P.dst σ (i.1.1,i.1.2.val) else P.src i.1

def isolated (P : Sites κ ν ω s r x y) (σ : Perms (Groups J) α) :=
  P.g ∘ pick P.a σ

variable (σ : Perms (Groups J) α)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem dst_inj (P : Sites κ ν ω s r x y) : Function.Injective (P.dst σ) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  obtain ⟨he, hf⟩ := Prod.mk.inj (P.pinInj h)
  change i = j at he
  subst j
  exact Prod.ext rfl ((σ i).injective hf)

omit [∀ e, DecidableEq (J e)] in
theorem src_iff (b : Partition P) (i : DonorIndex J P.a) (j : Groups J × α) :
    P.v j = Sum.inl (P.src i) ↔ j = (i.1,i.2.val) := by
  constructor
  · obtain ⟨l,k⟩ := j
    intro h
    by_cases hk : k = P.a
    · rw [(P.hv l k (P.tail l)).mpr ⟨hk,rfl⟩] at h
      exact (Sum.inr_ne_inl h).elim
    · let t : DonorIndex J P.a := (l,⟨k,hk⟩)
      have he : (Sum.inr (t,false) : (Groups J ⊕ κ) ⊕ DonorIndex J P.a × Bool) =
          .inr (i,false) := b.1 (h.trans (P.src_spec i).symm)
      have hi := (Prod.mk.inj (Sum.inr.inj he)).1
      exact congrArg (fun u : DonorIndex J P.a => (u.1,u.2.val)) hi
  · rintro rfl
    exact P.src_spec i

omit [∀ e, DecidableEq (J e)] in
theorem src_inj (b : Partition P) : Function.Injective P.src := by
  intro i j h
  have he := (src_iff b j (i.1,i.2.val)).mp (by rw [P.src_spec i,h])
  exact Prod.ext (Prod.mk.inj he).1 (Subtype.ext (Prod.mk.inj he).2)

omit [∀ e, DecidableEq (J e)] in
theorem src_ne (b : Partition P) (i : DonorIndex J P.a) (j : Groups J × α) :
    P.src i ≠ P.dst σ j := by
  intro h
  exact no_overlap b _ (j.1,σ j.1 j.2) ((P.src_spec i).trans (congrArg Sum.inl h))

omit [∀ e, DecidableEq (J e)] in
theorem prev_bij (b : Partition P) :
    Function.Bijective (Sum.elim (P.isolated σ) (P.attached σ)) := by
  have hi : Function.Injective (Sum.elim (P.isolated σ) (P.attached σ)) := by
    have hn (i : Groups J) (j : DonorIndex J P.a) :
        P.dst σ (i,P.a) ≠ P.dst σ (j.1,j.2.val) :=
      fun h => j.2.property (Prod.mk.inj (P.dst_inj σ h)).2.symm
    have hj (i j : DonorIndex J P.a) :
        P.dst σ (i.1,i.2.val) = P.dst σ (j.1,j.2.val) → i = j := by
      intro h
      have he := Prod.mk.inj (P.dst_inj σ h)
      exact Prod.ext he.1 (Subtype.ext he.2)
    rintro (i | ⟨i,_|_⟩) (j | ⟨j,_|_⟩) h
    · exact congrArg Sum.inl ((P.pinInj.comp (pick_injective P.a σ)) h)
    · exact (src_ne σ b j (i,P.a) h.symm).elim
    · exact (hn i j h).elim
    · exact (src_ne σ b i (j,P.a) h).elim
    · rw [src_inj b (show P.src i = P.src j from h)]
    · exact (src_ne σ b i (j.1,j.2.val) h).elim
    · exact (hn j i h.symm).elim
    · exact (src_ne σ b j (i.1,i.2.val) h.symm).elim
    · rw [hj i j h]
  refine ⟨hi,?_⟩
  have hp (i : Groups J) (k : α) :
      ∃ l, Sum.elim (P.isolated σ) (P.attached σ) l = P.g (i,k) := by
    let j := (σ i).symm k
    have hj : P.dst σ (i,j) = P.g (i,k) := by simp [dst,j]
    by_cases ha : j = P.a
    · rw [ha] at hj
      exact ⟨.inl i,hj⟩
    · exact ⟨.inr ((i,⟨j,ha⟩),true),hj⟩
  intro u
  obtain ⟨(i|k) | ⟨j,_|_⟩,he⟩ := b.2 (.inl u)
  · exact (Sum.inl.inj he : P.g (i,P.a) = u) ▸ hp i P.a
  · exact (Sum.inr_ne_inl he).elim
  · change P.v (j.1,j.2.val) = _ at he
    rw [P.src_spec] at he
    exact ⟨.inr (j,false),Sum.inl.inj he⟩
  · exact (Sum.inl.inj he : P.g (j.1,j.2.val) = u) ▸ hp j.1 j.2.val

def Partition.index (b : Partition P) :=
  Equiv.ofBijective _ (prev_bij σ b)

omit [∀ e, DecidableEq (J e)] in
theorem target_row (b : Partition P) (i : Groups J × α) (j : ν) :
    (activated P.v P.g σ).toBlocks₁₁ (P.dst σ i) j =
      if P.v i = Sum.inl j then 1 else 0 := by
  have hn (l : Groups J × α) : Sum.inl (P.dst σ i) ≠ P.v l :=
    Ne.symm (no_overlap b l (i.1,σ i.1 i.2))
  have hi (l : Groups J × α) :
      Sum.inl (P.dst σ i) = (Boundary.target (κ := κ) P.g σ l) ↔ i = l :=
    ⟨fun h => P.dst_inj σ (Sum.inl.inj h), by rintro rfl; rfl⟩
  change activated P.v P.g σ (.inl (P.dst σ i)) (.inl j) = _
  simp [activated,edges,Matrix.mul_apply,inc_entry,hn,eq_comm (a := Sum.inl j)]
  rw [Finset.sum_eq_single i]
  · simp [show Sum.inl (P.dst σ i) = Boundary.target (κ := κ) P.g σ i from rfl]
  · intro l _ h
    have hl := mt (hi l).mp (Ne.symm h)
    simp [hl]
  · simp

omit [∀ e, DecidableEq (J e)] in
theorem source_row (b : Partition P) (i : DonorIndex J P.a) (j : ν) :
    (activated P.v P.g σ).toBlocks₁₁ (P.src i) j =
      if P.dst σ (i.1,i.2.val) = j then 1 else 0 := by
  have hn (l : Groups J × α) :
      Sum.inl (P.src i) ≠ (Boundary.target (κ := κ) P.g σ l) :=
    fun h => src_ne σ b i l (Sum.inl.inj h)
  have he (l : Groups J × α) : Sum.inl (P.src i) = P.v l ↔ (i.1,i.2.val) = l :=
    eq_comm.trans ((src_iff b i l).trans eq_comm)
  change activated P.v P.g σ (.inl (P.src i)) (.inl j) = _
  simp [activated,edges,Matrix.mul_apply,inc_entry,hn]
  rw [Finset.sum_eq_single (i.1,i.2.val)]
  · simp [P.src_spec i,Boundary.target,dst,eq_comm]
  · intro l _ h
    have hl := mt (he l).mp (Ne.symm h)
    simp [hl]
  · simp

omit [∀ e, DecidableEq (J e)] in
theorem pin_row (b : Partition P) (i : Groups J) (j : ν) :
    (activated P.v P.g σ).toBlocks₁₁ (P.isolated σ i) j = 0 := by
  change (activated P.v P.g σ).toBlocks₁₁ (P.dst σ (i,P.a)) j = _
  rw [target_row σ b, (P.hv _ _ (P.tail i)).mpr ⟨rfl,rfl⟩,if_neg Sum.inr_ne_inl]

omit [∀ e, DecidableEq (J e)] in
theorem partner_row (b : Partition P) (i : DonorIndex J P.a) (c : Bool) (j : ν) :
    (activated P.v P.g σ).toBlocks₁₁ (P.attached σ (i,c)) j =
      if P.attached σ (i,!c) = j then 1 else 0 := by
  cases c
  · exact source_row σ b i j
  · change (activated P.v P.g σ).toBlocks₁₁ (P.dst σ (i.1,i.2.val)) j =
       if P.src i = j then 1 else 0
    simp only [target_row σ b,P.src_spec,Sum.inl.injEq]

end RandomLift.Green.Sites
end
