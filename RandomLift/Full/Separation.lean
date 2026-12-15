import RandomLift.Full.Selection
import RandomLift.Full.BlockBound

/-!
# Separation from checks on the original lift

The approximation D is the canonical direct sum selected by the shell
and donor partition. The new matching is only used in the ideal reference.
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

theorem Partition.split (b : Partition P) (z : ℂ) :
    Split P.shell P.donor (b.D z) := by
  refine ⟨b,?_,?_,?_⟩
  · intro i j; simp [Partition.D]
  · intro i j; simp [Partition.D]
  · intro i j h; simp [Partition.D,h]

theorem Partition.unit (b : Partition P) (hz : 0 < z.im) :
    IsUnit (b.D z) := by
  apply (b.split z).unit
  · rw [b.core]
    exact green_submatrix_isUnit (adjacency_hermitian _) hz (P.inj.comp P.shell_injective)
  · intro i
    change IsUnit ((b.D z).submatrix (P.pair i) (P.pair i))
    rw [b.block]
    exact green_submatrix_isUnit (adjacency_hermitian _) hz (P.inj.comp (pair_injective i b))

theorem Partition.core_inverse (b : Partition P) (hz : 0 < z.im) :
    ((b.D z)⁻¹).submatrix P.shell P.shell = (P.shellMatrix z)⁻¹ := by
  rw [(b.split z).inverse_core (b.unit hz), b.core]

theorem Partition.block_inverse (b : Partition P) (hz : 0 < z.im) (i : DonorIndex J P.a) :
    ((b.D z)⁻¹).submatrix (P.pair i) (P.pair i) = (P.pairMatrix z i)⁻¹ := by
  have h := (b.split z).inverse_pair (b.unit hz) i
  change ((b.D z)⁻¹).submatrix (P.pair i) (P.pair i) =
    ((b.D z).submatrix (P.pair i) (P.pair i))⁻¹ at h
  rw [b.block] at h
  exact h

theorem Partition.inverse_bound (b : Partition P) (hz : 0 < z.im)
    {C t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t)
    (hcore : ‖(P.shellMatrix z)⁻¹‖ ≤ C)
    (hp : ∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v‖ ≤ t) :
    ‖(b.D z)⁻¹‖ ≤ C + 2*t := by
  apply ((b.split z).inverse (b.unit hz)).op hc ht
  · rw [b.core_inverse hz]; exact hcore
  · intro i u v
    have h := hp i u v
    rw [← b.block_inverse hz] at h
    exact h

theorem Partition.old (b : Partition P) (hz : 0 < z.im) :
    IsUnit (terminals P.a (P.oldH z) (P.h z)) ∧
      (terminals P.a (P.oldH z) (P.h z))⁻¹ = ((b.D z)⁻¹).submatrix P.pin P.pin :=
  P.identify_terminal hz (fun i => pair_injective i b) (b.core_inverse hz)
    (b.block_inverse hz) (b.terminal_zero z (b.unit hz))

/-- Only old pair and old shell bounds are needed for perturbation of
the Green compression. φ measures the interaction before inversion. -/
structure Estimates (b : Partition P) (z : ℂ) (B ε φ C t : ℝ) (d : ν → ℂ) where
  coreNonneg : 0 ≤ C
  pairNonneg : 0 ≤ t
  core : ‖(P.shellMatrix z)⁻¹‖ ≤ C
  pair : ∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v‖ ≤ t
  q : ∀ i, frozenQ ω z r i ≠ 0
  size : ∀ i, ‖frozenQ ω z r i‖ ≤ 2*B
  reference : ∀ i : Groups J × α, d (P.g i) = (frozenQ ω z r i.1)⁻¹
  B0 : 0 ≤ B
  oldError : ‖((b.D z)⁻¹ - activated P.v P.g 1).toBlocks₁₁ - diagonal d‖ ≤ ε
  ideal : ∀ σ, IdealPins (diagonal d + (activated P.v P.g σ).toBlocks₁₁)
    (P.g ∘ pick P.a σ) (frozenQ ω z r) B
  small : (C+2*t)*φ ≤ 1/2
  smallExt : 2*B*(ε+2*(C+2*t)^2*φ) ≤ 1/2

variable {b : Partition P} {B ε φ C t : ℝ} {d : ν → ℂ}

def Estimates.separate (h : Estimates b z B ε φ C t d) (hz : 0 < z.im)
    (hi : ‖P.K z - b.D z‖ ≤ φ) : Separation P z where
  B := B
  ε := ε
  φ := 2*(C+2*t)^2*φ
  d := d
  D := b.D z
  C := C+2*t
  unit := b.unit hz
  op := b.inverse_bound hz h.coreNonneg h.pairNonneg h.core h.pair
  small := (mul_le_mul_of_nonneg_left hi
    (add_nonneg h.coreNonneg (mul_nonneg (by norm_num) h.pairNonneg))).trans h.small
  interaction := mul_le_mul_of_nonneg_left hi (by positivity)
  oldUnit := (b.old hz).1
  refUnit := by
    apply Matrix.isUnit_diagonal.mpr
    apply isUnit_of_mul_eq_one _ (fun i : Groups J × α => (frozenQ ω z r i.1)⁻¹)
    funext i
    exact mul_inv_cancel₀ (h.q i.1)
  refBound := weighted_permutation_bound (e := Equiv.refl _)
    (mul_nonneg (by norm_num) h.B0) (fun i => h.size i.1)
    (fun _ _ => Matrix.diagonal_apply _ _ _)
  oldBlock := P.old_block (no_overlap b) h.q h.reference (b.old hz).2
  err := h.oldError
  smallExt := h.smallExt
  matching := h.ideal

/-- A raw donor sample passing the interaction test has all the old
inverse and perturbation data used by the boundary expansion. -/
def Estimates.accepted (h : Estimates b z B ε φ C t d) (hz : 0 < z.im)
    {F : Finset (V × Fin N)} (e : ↥F ≃ Groups J ⊕ κ)
    (he : ∀ i, P.f (P.shell (e i)) = i.val) (hp : 0 < φ)
    (hu : energy ω z F r P.a φ (raw P.a (origin ω s r)) ≤ 1) :
    Separation P z :=
  h.separate hz (b.interaction e he hp hu)

end RandomLift.Green.Sites
end
