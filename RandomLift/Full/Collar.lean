import RandomLift.Tree
import RandomLift.Blocks
import Mathlib.Tactic.Abel

/-!
# Comparisons on a connected core with separately attached pieces
-/

noncomputable section

open Matrix Finset

namespace RandomLift.Tree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open RandomLift.Blocks

variable {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]

omit [Fintype μ] [DecidableEq μ] in
/-- Compare two effective boundary diagonals. Repetitions in the tail map
encode multiple attachments to the same core vertex. -/
theorem collar_difference (A : Matrix ι ι ℂ) (tail : κ → ι)
    (q h : κ → ℂ) (i j : ι)
    (hq : IsUnit (A - inc tail * diagonal q * (inc tail)ᵀ))
    (hh : IsUnit (A - inc tail * diagonal h * (inc tail)ᵀ)) :
    let K := (A - inc tail * diagonal q * (inc tail)ᵀ)⁻¹
    let G := (A - inc tail * diagonal h * (inc tail)ᵀ)⁻¹
    G i j - K i j = ∑ a, K i (tail a) * (h a - q a) * G (tail a) j := by
  dsimp only
  have he : A - inc tail * diagonal h * (inc tail)ᵀ =
      A - inc tail * diagonal q * (inc tail)ᵀ -
        inc tail * diagonal (h-q) * (inc tail)ᵀ := by
    rw [show diagonal (h-q) = diagonal h - diagonal q from (Matrix.diagonal_sub h q).symm, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hd := supported_difference hq (he ▸ hh : IsUnit
    (A - inc tail * diagonal q * (inc tail)ᵀ - inc tail * diagonal (h-q) * (inc tail)ᵀ))
  rw [← he, mul_inc, inc_mul] at hd
  have hw := congrArg (fun M => M i j) hd
  dsimp only at hw
  rw [Matrix.sub_apply, Matrix.mul_apply] at hw
  simpa only [Matrix.mul_diagonal,
    Matrix.submatrix_apply, id_eq, Pi.sub_apply] using hw


/-- Splitting a graph into exterior (first) and core (second) coordinates
with one connecting edge for each pair (tail a, head a). -/
def attached (X : Matrix μ μ ℂ) (A : Matrix ι ι ℂ) (tail : κ → ι) (head : κ → μ) :=
  fromBlocks X (inc head * (inc tail)ᵀ) (inc tail * (inc head)ᵀ) A

/-- T.collar. The exterior inverse between attachment roots in distinct
pieces is zero. A different component may touch the same core vertex. -/
theorem collar (X : Matrix μ μ ℂ) (A : Matrix ι ι ℂ) (tail : κ → ι) (head : κ → μ)
    (q : κ → ℂ) (i j : ι) {c M : ℝ}
    (hx : IsUnit X) (hf : IsUnit (attached X A tail head))
    (hk : IsUnit (A - inc tail * diagonal q * (inc tail)ᵀ))
    (hsep : ∀ a b, a ≠ b → X⁻¹ (head a) (head b) = 0)
    (hc : 0 ≤ c) (hh : ∀ a, ‖X⁻¹ (head a) (head a) - q a‖ ≤ c)
    (hleft : ∑ a, ‖(A - inc tail * diagonal q * (inc tail)ᵀ)⁻¹ i (tail a)‖^2 ≤ M)
    (hright : ∑ a, ‖((attached X A tail head)⁻¹).toBlocks₂₂ (tail a) j‖^2 ≤ M) :
    ‖((attached X A tail head)⁻¹).toBlocks₂₂ i j -
        (A - inc tail * diagonal q * (inc tail)ᵀ)⁻¹ i j‖ ≤ c * M := by
  let h := fun a => X⁻¹ (head a) (head a)
  have hr : (inc head)ᵀ * X⁻¹ * inc head = diagonal h := by
    rw [restriction]
    ext a b
    simp only [Matrix.submatrix_apply, diagonal_apply]
    split
    · subst b
      rfl
    · exact hsep a b ‹a ≠ b›
  have he : inc tail * (inc head)ᵀ * X⁻¹ * (inc head * (inc tail)ᵀ) =
      inc tail * diagonal h * (inc tail)ᵀ := by
    rw [← hr]
    simp only [Matrix.mul_assoc]
  have hs := schur_block hx (show IsUnit
    (fromBlocks X (inc head * (inc tail)ᵀ) (inc tail * (inc head)ᵀ) A) from hf)
  rw [he] at hs
  let K := (A - inc tail * diagonal q * (inc tail)ᵀ)⁻¹
  let G := (A - inc tail * diagonal h * (inc tail)ᵀ)⁻¹
  unfold attached at hright ⊢
  rw [hs.2] at hright ⊢
  rw [collar_difference A tail q h i j hk hs.1]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, c/2 * (‖K i (tail a)‖^2 + ‖G (tail a) j‖^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [norm_mul]
      have he' : ‖h a - q a‖ ≤ c := hh a
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'
        (norm_nonneg _)) (norm_nonneg _)).trans ?_
      change ‖K i (tail a)‖ * c * ‖G (tail a) j‖ ≤ _
      linarith only [mul_nonneg hc (sq_nonneg (‖K i (tail a)‖ - ‖G (tail a) j‖))]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hleft hright)
        (by positivity : 0 ≤ c/2)).trans_eq (by ring)

end RandomLift.Tree

