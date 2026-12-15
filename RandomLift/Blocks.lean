import RandomLift.Algebra
import RandomLift.Resolvent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supported perturbations, deletion and the slot equations

All matrices are finite. A correction is written as U X V, with the sign convention
that the switched inverse is the inverse of A - U X V. Schur and Woodbury identities
are proved for arbitrary finite index types. The analytic norms in the second part
are Euclidean operator norms, including on rectangular matrices.
-/
noncomputable section
open Matrix
namespace RandomLift.Blocks

section Algebra
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- Inclusion matrix. Repeating a column models repeated interior tails. -/
def inc (f : κ → ι) : Matrix ι κ ℂ := (1 : Matrix ι ι ℂ).submatrix id f

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem inc_entry (f : κ → ι) (i : ι) (j : κ) :
    inc f i j = if i = f j then 1 else 0 := by
  simp [inc, Matrix.one_apply]

omit [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] in
theorem mul_inc (A : Matrix μ ι ℂ) (f : κ → ι) :
    A * inc f = A.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply, inc_entry]

omit [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] in
theorem inc_mul (A : Matrix ι μ ℂ) (f : κ → ι) :
    (inc f)ᵀ * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply, inc_entry]

omit [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
theorem restriction (A : Matrix ι ι ℂ) (f : κ → ι) (g : μ → ι) :
    (inc f)ᵀ * A * inc g = A.submatrix f g := by
  rw [mul_inc, inc_mul]
  rfl

omit [Fintype κ] in
theorem inc_orthogonal {f : κ → ι} (hf : Function.Injective f) :
    (inc f)ᵀ * inc f = 1 := by
  rw [inc_mul]
  ext i j
  simp [inc_entry, Matrix.one_apply, hf.eq_iff]

/-- F.delete. The lower-right block of the inverse is the inverse of
the Schur complement. This simultaneously proves the required unit condition. -/
theorem schur_block {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    {C : Matrix κ ι ℂ} {D : Matrix κ κ ℂ}
    (hA : IsUnit A) (h : IsUnit (fromBlocks A B C D)) :
    IsUnit (D - C * A⁻¹ * B) ∧
    ((fromBlocks A B C D)⁻¹).toBlocks₂₂ = (D - C * A⁻¹ * B)⁻¹ := by
  letI := hA.invertible
  have hs : IsUnit (D - C * ⅟ A * B) :=
    Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mp h
  letI := hs.invertible
  letI := h.invertible
  constructor
  · simpa only [Matrix.invOf_eq_nonsing_inv] using hs
  · have E := congrArg Matrix.toBlocks₂₂ (Matrix.invOf_fromBlocks₁₁_eq A B C D)
    simpa only [Matrix.toBlocks_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv] using E

/-- F.delete. Write the first block for the deleted coordinates and the
second for their full complement. Here the input matrix is the Green matrix. -/
theorem schur_delete {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    {C : Matrix κ ι ℂ} {D : Matrix κ κ ℂ}
    (hA : IsUnit A) (h : IsUnit (fromBlocks A B C D)) :
    (((fromBlocks A B C D)⁻¹).toBlocks₂₂)⁻¹ = D - C * A⁻¹ * B := by
  rcases schur_block hA h with ⟨hs, he⟩
  rw [he, Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hs)]

/-- F.delete. Restrict the result after deletion to a further family of indices.
The inverse of this restriction is the compression of the inverse on the union. -/
theorem schur_compress {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    {C : Matrix κ ι ℂ} {D : Matrix κ κ ℂ} (f : μ → κ)
    (hA : IsUnit A) (h : IsUnit (fromBlocks A B C D))
    (hU : IsUnit (fromBlocks A (B.submatrix id f) (C.submatrix f id) (D.submatrix f f))) :
    let Gdel := (((fromBlocks A B C D)⁻¹).toBlocks₂₂)⁻¹
    Gdel.submatrix f f = D.submatrix f f - C.submatrix f id * A⁻¹ * B.submatrix id f ∧
    (Gdel.submatrix f f)⁻¹ =
      ((fromBlocks A (B.submatrix id f) (C.submatrix f id) (D.submatrix f f))⁻¹).toBlocks₂₂ := by
  dsimp only
  have hd := schur_delete hA h
  have hc : ((((fromBlocks A B C D)⁻¹).toBlocks₂₂)⁻¹).submatrix f f =
      D.submatrix f f - C.submatrix f id * A⁻¹ * B.submatrix id f := by
    rw [hd, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_mul _ _ f id f Function.bijective_id,
      Matrix.submatrix_mul _ _ f id id Function.bijective_id, Matrix.submatrix_id_id]
  exact ⟨hc, by rw [hc, (schur_block hA hU).2]⟩

omit [DecidableEq κ] in
/-- Matrix equation before solving for the updated restriction. -/
theorem supported_difference {A : Matrix ι ι ℂ} {U : Matrix ι κ ℂ}
    {X : Matrix κ κ ℂ} {V : Matrix κ ι ℂ}
    (hA : IsUnit A) (hB : IsUnit (A - U * X * V)) :
    (A - U * X * V)⁻¹ - A⁻¹ =
      A⁻¹ * U * X * (V * (A - U * X * V)⁻¹) := by
  have h := Matrix.inv_sub_inv (iff_of_true hA hB)
  rw [sub_right_comm, sub_self, zero_sub] at h
  rw [← neg_sub, h, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]

theorem slot_equation {A : Matrix ι ι ℂ} {U : Matrix ι κ ℂ}
    {X : Matrix κ κ ℂ} {V : Matrix κ ι ℂ}
    (hA : IsUnit A) (hB : IsUnit (A - U * X * V)) :
    (1 - V * A⁻¹ * U * X) * (V * (A - U * X * V)⁻¹) = V * A⁻¹ := by
  have h := congrArg (fun T => V * T) (supported_difference hA hB)
  dsimp only at h
  rw [Matrix.mul_sub] at h
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
  rw [sub_eq_iff_eq_add] at h
  conv_lhs => rw [h, add_comm]
  simp only [Matrix.mul_assoc]

/-- B.identity. Both exact equations on the original interior, allowing
noninjective columns in J. Transpose here is ordinary transpose. -/
theorem boundary_identity {A : Matrix ι ι ℂ} {J : Matrix ι κ ℂ}
    {D : Matrix κ κ ℂ} (hA : IsUnit A) (hB : IsUnit (A - J * D * Jᵀ)) :
    let P := A⁻¹
    let G := (A - J * D * Jᵀ)⁻¹
    G - P = P * J * D * (Jᵀ * G) ∧
    Jᵀ * G = Jᵀ * P + Jᵀ * P * J * D * (Jᵀ * G) := by
  refine ⟨supported_difference hA hB, ?_⟩
  have h := slot_equation hA hB
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h
  exact h

/-- S.woodbury. Invertibility of the small factor and the new compression
follows from invertibility of the old compression and the two full operators. -/
theorem woodbury {A : Matrix ι ι ℂ} {U : Matrix ι κ ℂ}
    {X : Matrix κ κ ℂ} {V : Matrix κ ι ℂ}
    (hA : IsUnit A) (hB : IsUnit (A - U * X * V)) (hS : IsUnit (V * A⁻¹ * U)) :
    let G := A⁻¹
    let G' := (A - U * X * V)⁻¹
    let S := V * G * U
    let T := V * G' * U
    let K := 1 - S * X
    IsUnit K ∧ IsUnit T ∧ T⁻¹ = S⁻¹ - X ∧
    G' = G + G * U * X * K⁻¹ * (V * G) := by
  let S := V * A⁻¹ * U
  let G' := (A - U * X * V)⁻¹
  let T := V * G' * U
  let K := 1 - S * X
  have hs : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have he : K * (V * G') = V * A⁻¹ := slot_equation hA hB
  have hex : K * T = S := by
    unfold T
    rw [← Matrix.mul_assoc, he]
  have hd : IsUnit (K.det * T.det) := by rw [← Matrix.det_mul, hex]; exact hs
  have hk := isUnit_of_mul_isUnit_left hd
  have htu := isUnit_of_mul_isUnit_right hd
  refine ⟨K.isUnit_iff_isUnit_det.mpr hk, T.isUnit_iff_isUnit_det.mpr htu, ?_, ?_⟩
  · have hi : T⁻¹ = S⁻¹ * K := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.mul_assoc, hex, Matrix.nonsing_inv_mul _ hs]
    change T⁻¹ = S⁻¹ - X
    rw [hi]
    unfold K
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs,
      Matrix.one_mul]
  · have hev : K⁻¹ * (V * A⁻¹) = V * G' := by
      rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hk, Matrix.one_mul]
    change G' = A⁻¹ + A⁻¹ * U * X * K⁻¹ * (V * A⁻¹)
    rw [Matrix.mul_assoc _ K⁻¹ _, hev, add_comm, ← sub_eq_iff_eq_add]
    exact supported_difference hA hB

end Algebra


/-- A norm-independent Neumann estimate. Used once with the Euclidean operator
norm and once with the row norm. -/
theorem perturb {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {A X E : R} {C : ℝ} (hA : IsUnit A) (hl : X*A = 1) (hr : A*X = 1)
    (hC : ‖X‖ ≤ C) (hE : C * ‖E‖ ≤ 1 / 2) :
    IsUnit (A+E) ∧ ∀ Y : R, (A+E)*Y = 1 →
      ‖Y‖ ≤ 2*C ∧ ‖Y-X‖ ≤ 2*C^2*‖E‖ ∧
      ‖Y-X+X*E*X‖ ≤ 2*C^3*‖E‖^2 := by
  have hC0 := (norm_nonneg _).trans hC
  have hb : ‖X*E‖ ≤ C * ‖E‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  constructor
  · have hu : IsUnit (1 - -(X*E)) := isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
    have h := hA.mul hu
    rwa [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hr, one_mul] at h
  intro Y hY
  have hy := congrArg (fun T => X * T) hY
  dsimp only at hy
  rw [← mul_assoc, mul_add, hl, add_mul, one_mul, mul_one] at hy
  have hs := eq_sub_of_add_eq hy
  have hm : ‖Y‖ ≤ 2*C := by
    have hn : ‖Y‖ ≤ C + 1/2 * ‖Y‖ := by
      conv_lhs => rw [hs]
      exact (norm_sub_le _ _).trans (add_le_add hC ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hb.trans hE) (norm_nonneg _))))
    linarith
  have hd : Y-X = -(X*E*Y) := by
    rw [sub_eq_iff_eq_add, neg_add_eq_sub]
    exact hs
  have hd' : ‖Y-X‖ ≤ 2*C^2*‖E‖ := by
    rw [hd, norm_neg]
    calc
      ‖X*E*Y‖ ≤ ‖X*E‖*‖Y‖ := norm_mul_le _ _
      _ ≤ (C*‖E‖)*(2*C) := by gcongr
      _ = _ := by ring
  refine ⟨hm, hd', ?_⟩
  have he : Y-X+X*E*X = X*E*(X-Y) := by
    rw [hd, mul_sub, neg_add_eq_sub]
  rw [he]
  calc
    ‖X*E*(X-Y)‖ ≤ ‖X*E‖*‖X-Y‖ := norm_mul_le _ _
    _ ≤ (C*‖E‖)*(2*C^2*‖E‖) := by rw [norm_sub_rev]; gcongr
    _ = _ := by ring

section Euclidean
open scoped Matrix.L2OpNorm
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

omit [DecidableEq ι] in
theorem entry_le_op (X : Matrix ι κ ℂ) (x : ι) (y : κ) : ‖X x y‖ ≤ ‖X‖ := by
  have h := X.l2_opNorm_mulVec (EuclideanSpace.single y (1:ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  have h1 := (PiLp.norm_apply_le _ x).trans h
  change ‖(X *ᵥ Pi.single y 1) x‖ ≤ _ at h1
  simpa only [Matrix.mulVec_single_one, Matrix.transpose_apply] using h1

/-- B.inverse, Euclidean operator norm. The middle estimate also controls
the effect of the interaction matrix in R.split and B.split. -/
theorem inverse_estimate {A E : Matrix ι ι ℂ} {C : ℝ}
    (hA : IsUnit A) (hC : ‖A⁻¹‖ ≤ C) (hE : C * ‖E‖ ≤ 1/2) :
    IsUnit (A+E) ∧ ‖(A+E)⁻¹‖ ≤ 2*C ∧
    ‖(A+E)⁻¹ - A⁻¹‖ ≤ 2*C^2*‖E‖ ∧
    ‖(A+E)⁻¹ - A⁻¹ + A⁻¹*E*A⁻¹‖ ≤ 2*C^3*‖E‖^2 := by
  have hd := A.isUnit_iff_isUnit_det.mp hA
  obtain ⟨hu, h⟩ := perturb hA (Matrix.nonsing_inv_mul _ hd) (Matrix.mul_nonsing_inv _ hd) hC hE
  exact ⟨hu, h _ (Matrix.mul_nonsing_inv _ ((A+E).isUnit_iff_isUnit_det.mp hu))⟩

/-- R.cancel and B.effective. Keep only the structured error E at first
order, paying the full linear cost of the unstructured interaction Φ. -/
theorem quadratic_remainder {A E Φ : Matrix ι ι ℂ} {C ε φ : ℝ}
    (hA : IsUnit A) (hC : ‖A⁻¹‖ ≤ C) (hE : ‖E‖ ≤ ε) (hΦ : ‖Φ‖ ≤ φ)
    (hs : C * (ε + φ) ≤ 1/2) :
    let Y := (A + (E + Φ))⁻¹
    IsUnit (A + (E + Φ)) ∧ ‖Y‖ ≤ 2*C ∧
      ‖Y - A⁻¹ + A⁻¹*E*A⁻¹‖ ≤ 2*C^3*(ε+φ)^2 + C^2*φ := by
  have hc := (norm_nonneg _).trans hC
  have hφ0 := (norm_nonneg _).trans hΦ
  have hq : ‖E + Φ‖ ≤ ε + φ := (norm_add_le _ _).trans (add_le_add hE hΦ)
  obtain ⟨hu, hy, _, hr⟩ := inverse_estimate hA hC
    ((mul_le_mul_of_nonneg_left hq hc).trans hs)
  refine ⟨hu, hy, ?_⟩
  let Y := (A + (E + Φ))⁻¹
  have ht : ‖A⁻¹ * Φ * A⁻¹‖ ≤ C^2 * φ := by
    calc
      ‖A⁻¹ * Φ * A⁻¹‖ ≤ ‖A⁻¹ * Φ‖ * ‖A⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖A⁻¹‖ * ‖Φ‖) * ‖A⁻¹‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ C * φ * C := by gcongr
      _ = _ := by ring
  have he : Y - A⁻¹ + A⁻¹*E*A⁻¹ =
      (Y - A⁻¹ + A⁻¹*(E + Φ)*A⁻¹) - A⁻¹*Φ*A⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc, add_sub_cancel_right]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (hr.trans (by gcongr)) ht)


/-- Coordinate inclusion has norm at most one, including the empty case. -/
theorem inc_norm {f : κ → ι} (hf : Function.Injective f) :
    ‖inc f‖ ≤ 1 ∧ ‖(inc f)ᵀ‖ ≤ 1 := by
  have ht : (inc f)ᴴ = (inc f)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have ho := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix κ κ ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at ho
  have hi := Matrix.l2_opNorm_conjTranspose_mul_self (inc f)
  rw [ht, inc_orthogonal hf] at hi
  rw [← ht, Matrix.l2_opNorm_conjTranspose, and_self]
  have : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by nlinarith
  nlinarith

/-- Principal compression does not enlarge Euclidean operator norm. -/
theorem compression {f : κ → ι} (hf : Function.Injective f) (A : Matrix ι ι ℂ) :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  rw [← restriction]
  calc
    _ ≤ ‖(inc f)ᵀ * A‖ * ‖inc f‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(inc f)ᵀ‖ * ‖A‖) * ‖inc f‖ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖A‖) * 1 := by
      obtain ⟨h, ht⟩ := inc_norm hf
      gcongr
    _ = _ := by ring

/-- B.split. Restriction after the supported update leaves a common error
from the old compression; this also proves the size bound for R.split. -/
theorem switch_split {A : Matrix ι ι ℂ} {U : Matrix ι κ ℂ} {V : Matrix κ ι ℂ}
    {Ξ D W : Matrix κ κ ℂ} {C : ℝ} {f : μ → κ} (hf : Function.Injective f)
    (hA : IsUnit A) (hB : IsUnit (A - U * Ξ * V))
    (hs : V * A⁻¹ * U = D + W) (hD : IsUnit D)
    (hC : ‖D⁻¹‖ ≤ C) (hW : C * ‖W‖ ≤ 1/2) :
    let Φ := (D + W)⁻¹ - D⁻¹
    let T := V * (A - U * Ξ * V)⁻¹ * U
    T⁻¹ = D⁻¹ - Ξ + Φ ∧ ‖Φ‖ ≤ 2*C^2*‖W‖ ∧
    (T⁻¹).submatrix f f = (D⁻¹ - Ξ).submatrix f f + Φ.submatrix f f ∧
    ‖Φ.submatrix f f‖ ≤ 2*C^2*‖W‖ := by
  obtain ⟨hu, _, hw, _⟩ := inverse_estimate hD hC hW
  have h := (woodbury hA hB (hs.symm ▸ hu : IsUnit (V * A⁻¹ * U))).2.2.1
  dsimp only at h ⊢
  rw [hs] at h
  have he : (D + W)⁻¹ - Ξ = D⁻¹ - Ξ + ((D + W)⁻¹ - D⁻¹) := by
    rw [sub_add_eq_add_sub, add_comm _ (_ - _), sub_add_cancel]
  rw [h, he]
  exact ⟨rfl, hw, rfl, (compression hf _).trans hw⟩

omit [DecidableEq μ] in
/-- B.leading in matrix form. The slot equation alone controls g, without
any input bound on the switched resolvent. The factors may be rectangular. -/
theorem leading {U D L : Matrix ι ι ℂ} {p g : Matrix ι κ ℂ} (l : Matrix μ ι ℂ)
    (hg : g = p + U * D * g) (hs : ‖U‖ * ‖D‖ ≤ 1/2) :
    ‖g‖ ≤ 2*‖p‖ ∧ ‖g - p‖ ≤ 2*‖U‖*‖D‖*‖p‖ ∧
    ‖l * D * g - l * L * p‖ ≤ ‖l‖ * (2*‖U‖*‖D‖^2 + ‖D-L‖) * ‖p‖ := by
  have h1 : ‖U*D*g‖ ≤ ‖U‖*‖D‖*‖g‖ := by
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h2 : ‖g‖ ≤ 2*‖p‖ := by
    have h : ‖g‖ ≤ ‖p‖ + 1/2 * ‖g‖ := by
      conv_lhs => rw [hg]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (h1.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))))
    linarith
  have h3 : ‖g - p‖ ≤ 2*‖U‖*‖D‖*‖p‖ := by
    conv_lhs => rw [hg, add_sub_cancel_left]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖U‖ * ‖D‖)).trans
      (le_of_eq (by ring)))
  refine ⟨h2, h3, ?_⟩
  have he : l * D * g - l * L * p = l * D * (g-p) + l * (D-L) * p := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  rw [he]
  calc
    _ ≤ ‖l * D * (g-p)‖ + ‖l * (D-L) * p‖ := norm_add_le _ _
    _ ≤ ‖l * D‖ * ‖g-p‖ + ‖l * (D-L)‖ * ‖p‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ ‖l‖ * ‖D‖ * (2*‖U‖*‖D‖*‖p‖) + ‖l‖ * ‖D-L‖ * ‖p‖ := by
      gcongr <;> exact Matrix.l2_opNorm_mul _ _
    _ = _ := by ring


/-- At most one nonzero in each row, along a permutation. -/
theorem weighted_permutation_bound {M : Matrix ι ι ℂ} {e : Equiv.Perm ι}
    {c : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, ‖c i‖ ≤ r)
    (h : ∀ i j, M i j = if e i = j then c i else 0) : ‖M‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖(EuclideanSpace.equiv ι ℂ).symm (M *ᵥ x)‖ ≤ r * ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hr,
    ← Real.sqrt_mul (sq_nonneg r)]
  apply Real.sqrt_le_sqrt
  rw [← Equiv.sum_comp e (fun i => ‖x i‖ ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(M *ᵥ x) i‖ ^ 2 ≤ _
  simp only [Matrix.mulVec, dotProduct, h, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, norm_mul, mul_pow]
  gcongr
  exact hc i

omit [Fintype κ] [DecidableEq κ] in
/-- A block structure with arbitrary labels is inherited by the inverse.
The proof commutes M with every coordinate block projection. -/
theorem inverse_blocks {M : Matrix ι ι ℂ} {π : ι → κ}
    (hM : IsUnit M) (hb : ∀ i j, π i ≠ π j → M i j = 0) :
    ∀ i j, π i ≠ π j → (M⁻¹) i j = 0 := by
  classical
  intro i j hij
  let d : ι → ℂ := fun k => if π i = π k then 1 else 0
  have he : M * diagonal d = diagonal d * M := by
    ext k l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hk : π k = π l
    · simp [d, hk, mul_comm]
    · rw [hb _ _ hk, zero_mul, mul_zero]
  have hd := M.isUnit_iff_isUnit_det.mp hM
  have hi : diagonal d * M⁻¹ = M⁻¹ * diagonal d := by
    have h := congrArg (fun T => M⁻¹ * T * M⁻¹) he
    dsimp only at h
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
      ← Matrix.mul_assoc M⁻¹, Matrix.mul_assoc _ M, Matrix.mul_nonsing_inv _ hd,
      Matrix.mul_one] at h
  have h := congrArg (fun T : Matrix ι ι ℂ => T i j) hi
  dsimp only at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  simpa [d, hij] using h

/-- Order the sample as all left ends followed by all right ends. -/
def pairs (a b : ι → ℂ) (σ : Equiv.Perm ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let P : Matrix ι ι ℂ := Matrix.of fun i j => if σ i = j then 1 else 0
  fromBlocks (diagonal a) P Pᵀ (diagonal b)

/-- Off-diagonal excess belongs to the original matching. -/
def oldError (δ : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 0 (diagonal δ) (diagonal δ) 0

/-- Both ends of the new pair indexed by i have label i. -/
def pairLabel (σ : Equiv.Perm ι) : ι ⊕ ι → ι := Sum.elim id σ.symm

variable {a b δ : ι → ℂ} {σ : Equiv.Perm ι}

omit [Fintype ι] in
theorem pair_blocks (a b : ι → ℂ) (σ : Equiv.Perm ι) :
    ∀ i j, pairLabel σ i ≠ pairLabel σ j → pairs a b σ i j = 0 := by
  rintro (i | i) (j | j) h
  · simpa [pairs, Matrix.diagonal_apply] using
      (if_neg (show i ≠ j from h) : (if i = j then a i else 0) = 0)
  · have hh : σ i ≠ j := fun he => h (σ.apply_eq_iff_eq_symm_apply.mp he)
    simp [pairs, hh]
  · have hh : σ j ≠ i := fun he => h (σ.apply_eq_iff_eq_symm_apply.mp he).symm
    simp [pairs, hh]
  · have hh : i ≠ j := fun he => h (congrArg σ.symm he)
    simp [pairs, Matrix.diagonal_apply, hh]

omit [Fintype ι] in
theorem moved_oldError {i : ι} (hi : σ i ≠ i) (δ : ι → ℂ) :
    ∀ u v, pairLabel σ u = i → pairLabel σ v = i → oldError δ u v = 0 := by
  rintro (u | u) (v | v) hu hv <;>
    simp only [pairLabel, Sum.elim_inl, Sum.elim_inr, id_eq, Equiv.symm_apply_eq] at hu hv <;>
    simp [oldError, Matrix.diagonal_apply, hu, hv, hi, Ne.symm hi]

theorem oldError_bound {ε : ℝ} (hε : 0 ≤ ε) (hδ : ∀ i, ‖δ i‖ ≤ ε) :
    ‖oldError δ‖ ≤ ε := by
  apply weighted_permutation_bound (e := Equiv.sumComm ι ι) (c := Sum.elim δ δ) hε
  · rintro (i | i) <;> exact hδ i
  · rintro (i | i) (j | j) <;>
      simp [oldError, Matrix.diagonal_apply]

omit [Fintype ι] in
/-- R.split, the linear identity for changing the old unit coupling. -/
theorem rematch_identity (a b δ : ι → ℂ) (σ : Equiv.Perm ι) :
    pairs a b 1 + oldError δ - (pairs 0 0 1 - pairs 0 0 σ) =
      pairs a b σ + oldError δ := by
  ext (i | i) (j | j) <;> simp [pairs, oldError, Matrix.diagonal_apply] <;> ring

theorem left_action (a b : ι → ℂ) (σ : Equiv.Perm ι)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (i : ι) (j : ι ⊕ ι) :
    (pairs a b σ * X) (.inl i) j =
      a i * X (.inl i) j + X (.inr (σ i)) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [pairs, Matrix.diagonal_apply, ite_mul]

/-- Exact vanishing on the unperturbed pair. This is obtained from two
entries of M * M⁻¹ = 1 and transpose symmetry, without choosing a basis
for a separate two-by-two matrix. -/
theorem zero_pair_defect (hA : IsUnit (pairs a b σ)) (i : ι) :
    let X := (pairs a b σ)⁻¹
    Algebra.defect (X (.inl i) (.inl i)) (X (.inl i) (.inr (σ i)))
      (X (.inr (σ i)) (.inr (σ i))) = 0 := by
  let M := pairs a b σ
  let X := M⁻¹
  have ht : Mᵀ = M := by
    ext (u|u) (v|v) <;> simp [M, pairs, Matrix.diagonal_apply, eq_comm] <;>
      split_ifs with h <;> simp_all
  have hs : Xᵀ = X := by rw [show X = M⁻¹ from rfl, Matrix.transpose_nonsing_inv, ht]
  have hs' : X (.inr (σ i)) (.inl i) = X (.inl i) (.inr (σ i)) :=
    congrArg (fun T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => T (.inl i) (.inr (σ i))) hs
  have hx : M * X = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hA)
  have he (j : ι ⊕ ι) :
      a i * X (.inl i) j + X (.inr (σ i)) j = if Sum.inl i = j then 1 else 0 := by
    rw [← left_action, ← Matrix.one_apply, hx]
  have h1 := he (.inl i)
  have h2 := he (.inr (σ i))
  simp only [hs', ↓reduceIte, reduceCtorEq] at h1 h2
  change Algebra.defect (X (.inl i) (.inl i)) (X (.inl i) (.inr (σ i)))
      (X (.inr (σ i)) (.inr (σ i))) = 0
  unfold Algebra.defect
  linear_combination X (.inl i) (.inr (σ i)) * h1 - X (.inl i) (.inl i) * h2


/-- R.cancel with the permutation fully explicit. No sparsity, vanishing or
norm hypotheses are needed on the perturbed Green matrix Y. -/
theorem rematched_defect {Φ Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {C ε φ : ℝ}
    (hY : Y = (pairs a b σ + (oldError δ + Φ))⁻¹) (hA : IsUnit (pairs a b σ))
    (hC : ‖(pairs a b σ)⁻¹‖ ≤ C) (hδ : ∀ j, ‖δ j‖ ≤ ε)
    (hΦ : ‖Φ‖ ≤ φ) (hs : C*(ε+φ) ≤ 1/2) (i : ι) :
    ‖Algebra.defect (Y (.inl i) (.inl i)) (Y (.inl i) (.inr (σ i)))
        (Y (.inr (σ i)) (.inr (σ i)))‖ ≤
      (4*(2*C)+1)*((if σ i = i then C^2*ε else 0) + (2*C^3*(ε+φ)^2 + C^2*φ)) := by
  let X := (pairs a b σ)⁻¹
  let E := oldError δ
  have hc := (norm_nonneg _).trans hC
  have hε := (norm_nonneg _).trans (hδ i)
  have hE : ‖E‖ ≤ ε := oldError_bound hε hδ
  obtain ⟨_, hYn, hr⟩ := quadratic_remainder hA hC hE hΦ hs
  rw [← hY] at hYn hr
  have hX : ∀ x y, ‖X x y‖ ≤ 2*C := fun x y =>
    (entry_le_op X x y).trans (hC.trans (by linarith))
  have hY' : ∀ x y, ‖Y x y‖ ≤ 2*C := fun x y => (entry_le_op Y x y).trans hYn
  have hbd : ‖X*E*X‖ ≤ C^2*ε := by
    have hxc : ‖X‖ ≤ C := hC
    calc
      _ ≤ ‖X*E‖*‖X‖ := norm_mul_le _ _
      _ ≤ ‖X‖*‖E‖*‖X‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ C*ε*C := by gcongr
      _ = _ := by ring
  have hd (x y : ι ⊕ ι) (hx : pairLabel σ x = i) (hy : pairLabel σ y = i) :
      ‖Y x y - X x y‖ ≤ (if σ i = i then C^2*ε else 0) + (2*C^3*(ε+φ)^2 + C^2*φ) := by
    have h₁ : ‖(X*E*X) x y‖ ≤ (if σ i = i then C^2*ε else 0) := by
      split_ifs with hi
      · exact (entry_le_op _ x y).trans hbd
      · rw [Algebra.movedCancellation (inverse_blocks hA (pair_blocks a b σ))
          (moved_oldError hi δ) hx hy, norm_zero]
    have h₂ : ‖(Y - X + X*E*X) x y‖ ≤ 2*C^3*(ε+φ)^2 + C^2*φ :=
      (entry_le_op _ x y).trans hr
    rw [Matrix.add_apply, Matrix.sub_apply] at h₂
    conv_rhs => rw [add_comm]
    exact (le_of_eq (congrArg norm (add_sub_cancel_right _ ((X*E*X) x y)).symm)).trans
      ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
  have hx : pairLabel σ (.inl i) = i := rfl
  have hy : pairLabel σ (.inr (σ i)) = i := σ.symm_apply_apply i
  have h := Algebra.defect_lipschitz (hY' _ _) (hY' _ _) (hX _ _) (hX _ _)
    (hd _ _ hx hx) (hd _ _ hx hy) (hd _ _ hy hy)
  have h0 : Algebra.defect (X (.inl i) (.inl i)) (X (.inl i) (.inr (σ i)))
      (X (.inr (σ i)) (.inr (σ i))) = 0 := zero_pair_defect hA i
  rwa [h0, sub_zero] at h


/-- R.split from the actual supported update, for all permutations at once.
The formula for Φ contains no σ. Its norm uses the operator interaction W. -/
theorem rematch_split {A : Matrix κ κ ℂ} {f : ι ⊕ ι → κ}
    {D W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {C : ℝ}
    (hA : IsUnit A) (hD : IsUnit D)
    (hs : (A⁻¹).submatrix f f = D + W)
    (hi : D⁻¹ = pairs a b 1 + oldError δ)
    (hC : ‖D⁻¹‖ ≤ C) (hW : C * ‖W‖ ≤ 1/2)
    (σ : Equiv.Perm ι)
    (hB : IsUnit (A - inc f * (pairs 0 0 1 - pairs 0 0 σ) * (inc f)ᵀ)) :
    let Φ := (D+W)⁻¹ - D⁻¹
    let B := A - inc f * (pairs 0 0 1 - pairs 0 0 σ) * (inc f)ᵀ
    let T := (B⁻¹).submatrix f f
    T⁻¹ = pairs a b σ + (oldError δ + Φ) ∧
    T = (pairs a b σ + (oldError δ + Φ))⁻¹ ∧ ‖Φ‖ ≤ 2*C^2*‖W‖ := by
  have hs' := (restriction A⁻¹ f f).trans hs
  have hu : IsUnit ((inc f)ᵀ * A⁻¹ * inc f) := by
    rw [hs']
    exact (inverse_estimate hD hC hW).1
  have ht := (woodbury hA hB hu).2.1
  obtain ⟨he, hΦ, _⟩ := switch_split Function.injective_id hA hB hs' hD hC hW
  rw [restriction] at ht he
  have hh : D⁻¹ - (pairs 0 0 1 - pairs 0 0 σ) = pairs a b σ + oldError δ :=
    by rw [hi, rematch_identity]
  rw [hh, add_assoc] at he
  exact ⟨he, by rw [← he, Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp ht)],
    hΦ⟩


/-- F.delete, changing an ordering preserves the norm and intertwines inversion. -/
theorem reorder {A : Matrix ι ι ℂ} (hA : IsUnit A) (e : κ ≃ ι) :
    ‖A.submatrix e e‖ = ‖A‖ ∧ (A.submatrix e e)⁻¹ = (A⁻¹).submatrix e e := by
  constructor
  · apply le_antisymm (compression e.injective A)
    have h := compression e.symm.injective (A.submatrix e e)
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h
  · apply Matrix.inv_eq_left_inv
    rw [Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.submatrix_one e e.injective]

end Euclidean

section Green
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {z : ℂ}

/-- F.delete for the resolvent itself. Delete the first summand and then
compress to f in the complementary summand. All unit conditions are deduced. -/
theorem green_delete {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (hA : A.IsHermitian) (hz : 0 < z.im) {f : μ → κ} (hf : Function.Injective f) :
    let G := green A z
    let U := Sum.map (id : ι → ι) f
    let T := (green A.toBlocks₂₂ z).submatrix f f
    T = G.toBlocks₂₂.submatrix f f -
        G.toBlocks₂₁.submatrix f id * (G.toBlocks₁₁)⁻¹ * G.toBlocks₁₂.submatrix id f ∧
    T⁻¹ = ((G.submatrix U U)⁻¹).toBlocks₂₂ := by
  let G := green A z
  let U := Sum.map (id : ι → ι) f
  have h1 : IsUnit G.toBlocks₁₁ := green_submatrix_isUnit hA hz Sum.inl_injective
  have h2 : IsUnit (fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂) := by
    rw [Matrix.fromBlocks_toBlocks]
    exact green_isUnit hA hz
  have he : fromBlocks G.toBlocks₁₁ (G.toBlocks₁₂.submatrix id f)
        (G.toBlocks₂₁.submatrix f id) (G.toBlocks₂₂.submatrix f f) = G.submatrix U U := by
    ext (i|i) (j|j) <;> rfl
  have h3 : IsUnit (G.submatrix U U) :=
    green_submatrix_isUnit hA hz (Function.injective_id.sumMap hf)
  rw [← he] at h3
  have h := schur_compress f h1 h2 h3
  have hg : G⁻¹ = A - Matrix.scalar (ι ⊕ κ) z :=
    Matrix.nonsing_inv_nonsing_inv _ (shift_det_isUnit hA hz)
  have hd : (A - Matrix.scalar (ι ⊕ κ) z).toBlocks₂₂ = A.toBlocks₂₂ - Matrix.scalar κ z := by
    ext i j
    change (A - Matrix.scalar (ι ⊕ κ) z) (.inr i) (.inr j) = _
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    rfl
  dsimp only at h
  rw [Matrix.fromBlocks_toBlocks, he, hg, hd] at h
  exact h

/-- S.woodbury specialized to any two Hermitian matrices differing on
the coordinates f. This applies on any principal minor as well. -/
theorem green_update {A B : Matrix ι ι ℂ} {X : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    {f : κ → ι} (hf : Function.Injective f)
    (h : B = A - inc f * X * (inc f)ᵀ) :
    let G := green A z
    let G' := green B z
    let S := G.submatrix f f
    let T := G'.submatrix f f
    let K := 1 - S * X
    IsUnit K ∧ IsUnit T ∧ T⁻¹ = S⁻¹ - X ∧
    G' = G + G.submatrix id f * X * K⁻¹ * G.submatrix f id := by
  have he : B - Matrix.scalar ι z = A - Matrix.scalar ι z - inc f * X * (inc f)ᵀ := by
    rw [h, sub_right_comm]
  have hu := shift_isUnit hB hz
  rw [he] at hu
  have hs := green_submatrix_isUnit hA hz hf
  unfold green at hs
  rw [← restriction] at hs
  have hw := woodbury (shift_isUnit hA hz) hu hs
  dsimp only at hw
  rw [restriction, restriction, mul_inc, inc_mul] at hw
  dsimp only [green]
  rw [he]
  exact hw
end Green

