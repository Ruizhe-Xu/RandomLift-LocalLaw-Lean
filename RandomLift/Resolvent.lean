import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Resolvents and eigenvector bounds

A finite self-adjoint operator is represented by a complex Hermitian matrix.
All norm estimates here are stated with explicit sums of squares, independent
of the norm instance on the type of matrices.
-/

open Matrix
open scoped ComplexConjugate

noncomputable section

namespace RandomLift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {z w : ℂ}

/-- The sign convention is the one for which the diagonal imaginary part is positive. -/
def green (A : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  (A - Matrix.scalar ι z)⁻¹

theorem scalar_eq_smul_one (z : ℂ) :
    Matrix.scalar ι z = z • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

theorem shift_mulVec (A : Matrix ι ι ℂ) (z : ℂ) (u : ι → ℂ) :
    (A - Matrix.scalar ι z) *ᵥ u = A *ᵥ u - z • u := by
  rw [Matrix.sub_mulVec, scalar_eq_smul_one, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

omit [DecidableEq ι] in
theorem dot_star_norm_sq (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

omit [DecidableEq ι] in
theorem hermitian_form_real (hA : A.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ (A *ᵥ u)).im = 0 := by
  have h := Matrix.star_dotProduct u (A *ᵥ u)
  rw [Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec, Complex.star_def] at h
  have t := congrArg Complex.im h
  rw [Complex.conj_im] at t
  linarith

/-- Coercivity before inversion. -/
theorem shift_form_im (hA : A.IsHermitian) (z : ℂ) (u : ι → ℂ) :
    (star u ⬝ᵥ ((A - Matrix.scalar ι z) *ᵥ u)).im = -z.im * ∑ x, ‖u x‖ ^ 2 := by
  rw [shift_mulVec, dotProduct_sub, dotProduct_smul, dot_star_norm_sq,
    smul_eq_mul, Complex.sub_im, hermitian_form_real hA, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re]
  ring

omit [DecidableEq ι] in
theorem sum_norm_sq_pos {u : ι → ℂ} (hu : u ≠ 0) : 0 < ∑ i, ‖u i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
    sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- A non-degenerate quadratic form excludes any kernel vector. -/
theorem matrix_isUnit_of_form {M : Matrix ι ι ℂ}
    (h : ∀ u : ι → ℂ, u ≠ 0 → (star u ⬝ᵥ (M *ᵥ u)).im ≠ 0) : IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  intro u v huv
  apply sub_eq_zero.mp
  by_contra hn
  apply h (u - v) hn
  rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero, Complex.zero_im]

/-- F.matrix. The determinant condition is deduced from the sign of the spectral height. -/
theorem shift_isUnit (hA : A.IsHermitian) (hz : 0 < z.im) :
    IsUnit (A - Matrix.scalar ι z) := by
  apply matrix_isUnit_of_form
  intro u hu
  rw [shift_form_im hA]
  exact mul_ne_zero (neg_ne_zero.mpr hz.ne') (sum_norm_sq_pos hu).ne'

theorem shift_det_isUnit (hA : A.IsHermitian) (hz : 0 < z.im) :
    IsUnit (A - Matrix.scalar ι z).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (shift_isUnit hA hz)

theorem green_isUnit (hA : A.IsHermitian) (hz : 0 < z.im) : IsUnit (green A z) := by
  rw [green, Matrix.isUnit_nonsing_inv_iff]
  exact shift_isUnit hA hz

theorem green_mul (hA : A.IsHermitian) (hz : 0 < z.im) :
    green A z * (A - Matrix.scalar ι z) = 1 :=
  Matrix.nonsing_inv_mul _ (shift_det_isUnit hA hz)

theorem mul_green (hA : A.IsHermitian) (hz : 0 < z.im) :
    (A - Matrix.scalar ι z) * green A z = 1 :=
  Matrix.mul_nonsing_inv _ (shift_det_isUnit hA hz)

theorem green_symm (hA : A.IsSymm) (z : ℂ) : (green A z).IsSymm := by
  change (green A z)ᵀ = green A z
  rw [green, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, hA.eq,
    Matrix.scalar_apply, Matrix.diagonal_transpose]

theorem green_continuousAt (hA : A.IsHermitian) (hz : 0 < z.im) (x y : ι) :
    ContinuousAt (fun w => green A w x y) z := by
  have h : Continuous (fun w : ℂ => A - Matrix.scalar ι w) := by
    simp only [scalar_eq_smul_one]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have h' : ContinuousAt Inv.inv (A - Matrix.scalar ι z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (shift_det_isUnit hA hz).ne_zero
  have he : Continuous (fun B : Matrix ι ι ℂ => B x y) :=
    continuous_id.matrix_elem x y
  exact he.continuousAt.comp (h'.comp (f := fun w : ℂ => A - Matrix.scalar ι w) (x := z) h.continuousAt)

/-- F.matrix. The inverse difference identity, retaining the complex factor. -/
theorem green_sub_green (hA : A.IsHermitian) (hz : 0 < z.im) (hw : 0 < w.im) :
    green A z - green A w = (z - w) • (green A z * green A w) := by
  have hd : (A - Matrix.scalar ι w) - (A - Matrix.scalar ι z) =
      (z - w) • (1 : Matrix ι ι ℂ) := by
    rw [sub_sub_sub_cancel_left, scalar_eq_smul_one, scalar_eq_smul_one, sub_smul]
  calc
    _ = green A z * ((A - Matrix.scalar ι w) - (A - Matrix.scalar ι z)) * green A w := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        mul_green hA hw, green_mul hA hz, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The Ward identity as a matrix equality. -/
theorem green_sub_adjoint (hA : A.IsHermitian) (hz : 0 < z.im) :
    green A z - (green A z)ᴴ = (z - conj z) • (green A z * (green A z)ᴴ) := by
  have hadj : (A - Matrix.scalar ι z)ᴴ - (A - Matrix.scalar ι z) =
      (z - conj z) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.conjTranspose_sub, hA.eq, sub_sub_sub_cancel_left, scalar_eq_smul_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, sub_smul]
  have hl : (A - Matrix.scalar ι z)ᴴ * (green A z)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, green_mul hA hz, Matrix.conjTranspose_one]
  calc
    _ = green A z * ((A - Matrix.scalar ι z)ᴴ - (A - Matrix.scalar ι z)) * (green A z)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        hl, green_mul hA hz, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by
      rw [hadj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- F.matrix. Ward's row identity. -/
theorem ward (hA : A.IsHermitian) (hz : 0 < z.im) (x : ι) :
    (∑ y, ‖green A z x y‖ ^ 2) = (green A z x x).im / z.im := by
  have h := congrArg (fun M : Matrix ι ι ℂ => (M x x).im) (green_sub_adjoint hA hz)
  have hdiag : (green A z * (green A z)ᴴ) x x =
      ((∑ y, ‖green A z x y‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_sum, Complex.normSq_eq_norm_sq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hdiag, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.sub_im, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re] at h
  apply (eq_div_iff hz.ne').mpr
  nlinarith

/-- Exact imaginary quadratic form. -/
theorem green_form_im (hA : A.IsHermitian) (hz : 0 < z.im) (u : ι → ℂ) :
    (star u ⬝ᵥ (green A z *ᵥ u)).im =
      z.im * ∑ x, ‖(green A z *ᵥ u) x‖ ^ 2 := by
  have h := shift_form_im hA z (green A z *ᵥ u)
  rw [Matrix.mulVec_mulVec, mul_green hA hz, Matrix.one_mulVec] at h
  rw [Matrix.star_dotProduct u (green A z *ᵥ u), Complex.star_def, Complex.conj_im, h]
  ring

theorem green_form_pos (hA : A.IsHermitian) (hz : 0 < z.im)
    {u : ι → ℂ} (hu : u ≠ 0) : 0 < (star u ⬝ᵥ (green A z *ᵥ u)).im := by
  rw [green_form_im hA hz]
  refine mul_pos hz (sum_norm_sq_pos ?_)
  intro h
  apply hu
  exact Matrix.mulVec_injective_iff_isUnit.mpr (green_isUnit hA hz)
    (h.trans (Matrix.mulVec_zero _).symm)

theorem ward_col (hA : A.IsHermitian) (hz : 0 < z.im) (x : ι) :
    (∑ y, ‖green A z y x‖ ^ 2) = (green A z x x).im / z.im := by
  have h := green_form_im hA hz (Pi.single x 1)
  rw [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul] at h
  apply (eq_div_iff hz.ne').mpr
  simp only [Matrix.transpose_apply] at h
  rw [h, mul_comm]

theorem green_im_pos (hA : A.IsHermitian) (hz : 0 < z.im) (x : ι) :
    0 < (green A z x x).im := by
  have ht : (Pi.single x 1 : ι → ℂ) ≠ 0 := by
    intro h
    have := congrFun h x
    simp at this
  have h := green_form_pos hA hz ht
  rw [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul] at h
  exact h


omit [DecidableEq ι] in
theorem dot_norm_sq_le (u v : ι → ℂ) :
    ‖u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h : ‖u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    simpa only [dotProduct, norm_mul] using
      norm_sum_le (Finset.univ : Finset ι) (fun i => u i * v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A dimension-free operator bound, expressed directly in the squared vector norm. -/
theorem green_mulVec_sq_le (hA : A.IsHermitian) (hz : 0 < z.im) (v : ι → ℂ) :
    z.im ^ 2 * (∑ i, ‖(green A z *ᵥ v) i‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 := by
  let u := green A z *ᵥ v
  by_cases hu : u = 0
  · change z.im ^ 2 * (∑ i, ‖u i‖ ^ 2) ≤ _
    simp only [hu, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := sum_norm_sq_pos hu
  have h : z.im * (∑ i, ‖u i‖ ^ 2) ≤ ‖star v ⬝ᵥ u‖ := by
    rw [← show (star v ⬝ᵥ u).im = z.im * ∑ i, ‖u i‖ ^ 2 from green_form_im hA hz v]
    exact Complex.im_le_norm _
  have hsq := (pow_le_pow_left₀ (mul_pos hz hp).le h 2).trans (dot_norm_sq_le (star v) u)
  simp only [Pi.star_apply, norm_star, mul_pow, sq (∑ i, ‖u i‖ ^ 2), ← mul_assoc] at hsq
  exact le_of_mul_le_mul_right hsq hp

/-- M.eigentest works with every normalized complex vector in a repeated eigenspace. -/
theorem eigentest (hA : A.IsHermitian) {u : ι → ℂ} {E η : ℝ}
    (hη : 0 < η) (he : A *ᵥ u = (E : ℂ) • u) (hu : (∑ x, ‖u x‖ ^ 2) = 1) (x : ι) :
    ‖u x‖ ^ 2 ≤ η * (green A ((E : ℂ) + (η : ℂ) * Complex.I) x x).im := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have him : z.im = η := by simp [z]
  have hz : 0 < z.im := him ▸ hη
  have hvec : u = ((E : ℂ) - z) • (green A z *ᵥ u) := by
    calc
      _ = green A z *ᵥ ((A - Matrix.scalar ι z) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, green_mul hA hz, Matrix.one_mulVec]
      _ = _ := by rw [shift_mulVec, he, ← sub_smul, Matrix.mulVec_smul]
  have hnorm : ‖(E : ℂ) - z‖ = η := by
    simp [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have hu' : ‖u x‖ = η * ‖green A z x ⬝ᵥ u‖ := by
    conv_lhs => rw [hvec, Pi.smul_apply, smul_eq_mul, norm_mul, hnorm]
    rfl
  have hcs := dot_norm_sq_le (green A z x) u
  rw [hu, mul_one, ward hA hz x, him] at hcs
  change ‖u x‖ ^ 2 ≤ η * (green A z x x).im
  rw [hu', mul_pow]
  calc
    _ ≤ η ^ 2 * ((green A z x x).im / η) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = η * (green A z x x).im := by
      rw [sq, mul_assoc, mul_div_cancel₀ _ hη.ne']


/-- Inclusion by zero extension, with entries indexed in the ambient set first. -/
def coordinateInclusion (f : κ → ι) := (1 : Matrix ι ι ℂ).submatrix id f

theorem coordinate_restriction {τ : Type*} (M : Matrix ι ι ℂ) (f : κ → ι) (g : τ → ι) :
    (coordinateInclusion f)ᴴ * M * coordinateInclusion g = M.submatrix f g := by
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype ι] in
theorem coordinateInclusion_apply (f : κ → ι) (i : ι) (j : κ) :
    coordinateInclusion f i j = if i = f j then 1 else 0 := by
  simp [coordinateInclusion, Matrix.one_apply]

theorem coordinate_isometry [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f) :
    (coordinateInclusion f)ᴴ * coordinateInclusion f = 1 := by
  simpa only [Matrix.mul_one, Matrix.submatrix_one f hf] using
    coordinate_restriction (1 : Matrix ι ι ℂ) f f

/-- F.matrix. Every principal compression is invertible, even for an empty set. -/
theorem green_submatrix_isUnit [Fintype κ] [DecidableEq κ]
    (hA : A.IsHermitian) (hz : 0 < z.im) {f : κ → ι} (hf : Function.Injective f) :
    IsUnit ((green A z).submatrix f f) := by
  apply matrix_isUnit_of_form
  intro u hu
  have hju : coordinateInclusion f *ᵥ u ≠ 0 := by
    intro h
    have hv := congrArg (fun v => (coordinateInclusion f)ᴴ *ᵥ v) h
    dsimp only at hv
    rw [Matrix.mulVec_mulVec, coordinate_isometry hf, Matrix.one_mulVec, Matrix.mulVec_zero] at hv
    exact hu hv
  have hp := green_form_pos hA hz hju
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, coordinate_restriction] at hp
  exact hp.ne'


/-- Cauchy–Schwarz in the resolvent identity uses one row and one column. -/
theorem green_difference_sq_le (hA : A.IsHermitian) (hz : 0 < z.im)
    (hw : 0 < w.im) (x y : ι) :
    ‖green A z x y - green A w x y‖ ^ 2 ≤ ‖z - w‖ ^ 2 *
      (((green A z x x).im / z.im) * ((green A w y y).im / w.im)) := by
  have t := dot_norm_sq_le (green A z x) (fun i => green A w i y)
  rw [ward hA hz x, ward_col hA hw y] at t
  rw [← Matrix.sub_apply, green_sub_green hA hz hw, Matrix.smul_apply,
    smul_eq_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left t (sq_nonneg _)

/-- Transfer of a squared column norm to a nearby parameter. -/
theorem ward_short_step (hA : A.IsHermitian) (hz : 0 < z.im)
    (hw : 0 < w.im) (hd : 2 * ‖z - w‖ ≤ z.im) (x : ι) :
    (green A w x x).im / w.im ≤ 4 * ((green A z x x).im / z.im) := by
  let X := (green A z x x).im / z.im
  let Y := (green A w x x).im / w.im
  let d := ‖z - w‖
  let m := ‖green A z x x - green A w x x‖
  have hx : 0 ≤ X := (div_pos (green_im_pos hA hz x) hz).le
  have hy : 0 ≤ Y := (div_pos (green_im_pos hA hw x) hw).le
  have hd' : 0 ≤ d := norm_nonneg _
  have hm : 0 ≤ m := norm_nonneg _
  have hsq : m ^ 2 ≤ d ^ 2 * (X * Y) := green_difference_sq_le hA hz hw x x
  have ham : 4 * m ≤ d * (4 * X + Y) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hsq, sq_nonneg (d * (4 * X - Y))]
  have hi : Y * w.im - X * z.im ≤ m := by
    dsimp only [X, Y, m]
    rw [div_mul_cancel₀ _ hw.ne', div_mul_cancel₀ _ hz.ne', ← Complex.sub_im, norm_sub_rev]
    exact Complex.im_le_norm _
  have hz' : z.im / 2 ≤ w.im := by
    have hi' := Complex.im_le_norm (z - w)
    rw [Complex.sub_im] at hi'
    linarith
  have hd'' : d ≤ z.im / 2 := by dsimp only [d]; linarith
  change Y ≤ 4 * X
  apply le_of_mul_le_mul_right _ hz
  linarith only [hi, ham, mul_le_mul_of_nonneg_left hz' hy,
    mul_le_mul_of_nonneg_right hd'' (show 0 ≤ 4 * X + Y by positivity)]

/-- C.ward. Only the diagonal at the starting parameter is assumed bounded.
The estimate is uniform in the two indices, with explicit constant 2. -/
theorem green_short_step {U : ℝ} (hA : A.IsHermitian) (hz : 0 < z.im)
    (hw : 0 < w.im) (hd : 2 * ‖z - w‖ ≤ z.im)
    (hub : ∀ x, (green A z x x).im ≤ U) (x y : ι) :
    ‖green A w x y - green A z x y‖ ≤ 2 * ‖z - w‖ * (U / z.im) := by
  have hu : 0 < U := (green_im_pos hA hz x).trans_le (hub x)
  have hx := div_le_div_of_nonneg_right (hub x) hz.le
  have hy := (ward_short_step hA hz hw hd y).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hub y) hz.le) (by norm_num))
  rw [norm_sub_rev]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (green_difference_sq_le hA hz hw x y).trans
  calc
    _ ≤ ‖z - w‖ ^ 2 * ((U / z.im) * (4 * (U / z.im))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hx hy
        (div_pos (green_im_pos hA hw y) hw).le (div_pos hu hz).le) (sq_nonneg _)
    _ = _ := by ring


/-- The N-scaled version of the short step used in transport. -/
theorem green_short_step_scaled {U N c : ℝ} (hA : A.IsHermitian) (hz : 0 < z.im)
    (hw : 0 < w.im) (hN : 0 < N) (hlarge : 2 * c ≤ N * z.im)
    (hd : ‖z - w‖ ≤ c / N) (hub : ∀ x, (green A z x x).im ≤ U) (x y : ι) :
    ‖green A w x y - green A z x y‖ ≤ (2 * c * U) / (N * z.im) := by
  have hu : 0 < U := (green_im_pos hA hz x).trans_le (hub x)
  have hd' : 2 * ‖z - w‖ ≤ z.im := by
    apply le_of_mul_le_mul_right _ hN
    linarith only [hlarge, (le_div_iff₀ hN).mp hd]
  apply (green_short_step hA hz hw hd' hub x y).trans
  calc
    _ ≤ 2 * (c / N) * (U / z.im) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (div_pos hu hz).le
    _ = _ := by ring

end RandomLift
end
