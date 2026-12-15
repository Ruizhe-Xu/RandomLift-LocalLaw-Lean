import RandomLift.Full.Baseline
import RandomLift.Full.CrossKernel

/-!
# Erasing interactions between donor blocks

The map from the augmented core and the ordered donor pairs to the
selected sites determines the approximation uniquely. A sample passing
the raw energy test satisfies the requisite operator norm bound.
-/
noncomputable section
open Matrix Finset RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm

namespace RandomLift.Green.Sites
variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Local.Site V N} {P : Sites κ ν ω s r x y}

/-- A partition of all selected sites into the augmented old collar and
disjoint donor pairs. This is purely an indexing condition. -/
def Partition (P : Sites κ ν ω s r x y) := Function.Bijective (Sum.elim P.shell P.donor)

def Partition.order (b : Partition P) :
    ((Groups J ⊕ κ) ⊕ DonorIndex J P.a × Bool) ≃ (ν ⊕ κ) :=
  Equiv.ofBijective _ b

def Partition.tag (b : Partition P) (i : ν ⊕ κ) := donorTag (b.order.symm i)

def Partition.D (b : Partition P) (z : ℂ) : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ :=
  Matrix.of fun i j => if b.tag i = b.tag j then P.K z i j else 0

variable (b : Partition P)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem pair_injective (i : DonorIndex J P.a) (b : Partition P) :
    Function.Injective (P.pair i) := by
  intro u v huv
  have h : (Sum.inr (i,u) : (Groups J ⊕ κ) ⊕ DonorIndex J P.a × Bool) =
      Sum.inr (i,v) := b.1 huv
  exact (Prod.mk.inj (Sum.inr.inj h)).2

omit [∀ e, DecidableEq (J e)] in
theorem no_overlap (b : Partition P) (i j : Groups J × α) : P.v i ≠ P.pin j := by
  intro he
  obtain ⟨l,k⟩ := i
  by_cases hk : k = P.a
  · subst k
    have h := (P.hv l P.a (P.tail l)).mpr ⟨rfl,rfl⟩
    rw [h] at he
    exact Sum.inr_ne_inl he
  let u : DonorIndex J P.a × Bool := ((l,⟨k,hk⟩),false)
  obtain ⟨m,t⟩ := j
  by_cases ht : t = P.a
  · subst t
    have h : (Sum.inr u : (Groups J ⊕ κ) ⊕ DonorIndex J P.a × Bool) = .inl (.inl m) := b.1 he
    exact Sum.inr_ne_inl h
  · let w : DonorIndex J P.a × Bool := ((m,⟨t,ht⟩),true)
    have h : (Sum.inr u : (Groups J ⊕ κ) ⊕ DonorIndex J P.a × Bool) = .inr w := b.1 he
    exact Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).2

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
@[simp] theorem Partition.tag_core (b : Partition P) (i : Groups J ⊕ κ) :
    b.tag (P.shell i) = none := by
  change donorTag (b.order.symm (b.order (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
@[simp] theorem Partition.tag_donor (b : Partition P) (i : DonorIndex J P.a × Bool) :
    b.tag (P.donor i) = some i.1 := by
  change donorTag (b.order.symm (b.order (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem Partition.core (b : Partition P) (z : ℂ) :
    (b.D z).submatrix P.shell P.shell = P.shellMatrix z := by
  ext i j
  simp [Partition.D, shellMatrix]

theorem Partition.block (b : Partition P) (z : ℂ) (i : DonorIndex J P.a) :
    (b.D z).submatrix (P.pair i) (P.pair i) = P.pairMatrix z i := by
  ext u v
  simp [Partition.D, pair, pairMatrix]

/-- A separated terminal is outside the old augmented block. Distinct
positions never share a donor pair. -/
theorem Partition.terminal_zero (b : Partition P) (z : ℂ) (hu : IsUnit (b.D z))
    (u v : Groups J × α) (hne : u ≠ v) (h : u.2 ≠ P.a ∨ v.2 ≠ P.a) :
    (b.D z)⁻¹ (P.pin u) (P.pin v) = 0 := by
  have hs := inverse_blocks (π := b.tag) hu
    (by intro i j he; simp [Partition.D,he])
  apply hs
  obtain ⟨i,t⟩ := u
  obtain ⟨j,w⟩ := v
  by_cases ht : t = P.a
  · subst t
    have hw : w ≠ P.a := h.resolve_left (not_not.mpr rfl)
    change b.tag (P.shell (.inl i)) ≠ b.tag (P.donor ((j,⟨w,hw⟩),true))
    simp
  by_cases hw : w = P.a
  · subst w
    change b.tag (P.donor ((i,⟨t,ht⟩),true)) ≠ b.tag (P.shell (.inl j))
    simp
  change b.tag (P.donor ((i,⟨t,ht⟩),true)) ≠ b.tag (P.donor ((j,⟨w,hw⟩),true))
  rw [b.tag_donor,b.tag_donor]
  intro he
  have hh := Prod.mk.inj (Option.some.inj he)
  exact hne (Prod.ext hh.1 (congrArg Subtype.val hh.2))

/-- Translation of the raw off-block energy to the actual order used
by the switch. Only the original shell needs a separate enumeration. -/
theorem Partition.interaction (b : Partition P) {F : Finset (V × Fin N)}
    (e : ↥F ≃ Groups J ⊕ κ) (he : ∀ i, P.f (P.shell (e i)) = i.val)
    {φ : ℝ} (hp : 0 < φ)
    (hu : energy ω z F r P.a φ (raw P.a (origin ω s r)) ≤ 1) :
    ‖P.K z - b.D z‖ ≤ φ := by
  let l := Equiv.sumCongr e (Equiv.refl (DonorIndex J P.a × Bool))
  let t := l.trans b.order
  have ht (i : Position F J P.a) : b.tag (t i) = donorTag i := by
    cases i with
    | inl i => exact b.tag_core (e i)
    | inr i => exact b.tag_donor i
  have hpos (i : Position F J P.a) :
      P.f (t i) = position ω F r P.a (raw P.a (origin ω s r)) i := by
    cases i with
    | inl i => exact he i
    | inr i =>
      obtain ⟨⟨j,k⟩,c⟩ := i
      change P.f (P.pair (j,k) c) = endpoint ω r P.a (raw P.a (origin ω s r)) ((j,k),c)
      rw [endpoint_slot]
      cases c
      · exact (P.donor_at _).1
      · exact (P.donor_at _).2
  apply accepted_op _ _ _ _ _ hp.le hu hp.ne' t
  intro i j
  simp only [Matrix.sub_apply,Partition.D,Matrix.of_apply,ht,Sites.K,
    Matrix.submatrix_apply,hpos,offBlock]
  split_ifs <;> simp

end RandomLift.Green.Sites
end
