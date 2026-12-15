import RandomLift.Local

/-!
# From physical path bounds to both local tests

The comparison works component by component, including isolated indices
outside the patch. It allows zeros in the kernel. The weighted mass test
uses only row bounds, since the inverses are transpose symmetric.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace RandomLift.Tree

section Sparse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every row of an invertible matrix has positive absolute mass. -/
theorem row_pos {A : Matrix ι ι ℂ} (ha : IsUnit A)
    {W : ι → ι → ℝ} (hp : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j) (i : ι) :
    0 < ∑ j, W i j := by
  have hn (j : ι) : 0 ≤ W i j := (norm_nonneg _).trans (hp i j)
  refine Finset.sum_pos' (fun j _ => hn j) ?_
  by_contra h
  have hz (j : ι) : A⁻¹ i j = 0 := by
    exact norm_le_zero_iff.mp ((hp i j).trans (le_of_not_gt fun hj =>
      h ⟨j,mem_univ j,hj⟩))
  have hid := congrArg (fun M => M i i)
    (A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp ha))
  simp [Matrix.mul_apply, hz] at hid

omit [DecidableEq ι] in
/-- A comparison principle for sparse kernels. The sum of the columns is
strictly positive even where individual columns vanish. -/
theorem sparse_absorption {W K : ι → ι → ℝ}
    (hw : ∀ i, 0 < ∑ j, W i j)
    (hk : ∀ i j, 0 ≤ K i j) (hhalf : ∀ i j, ∑ x, K i x * W x j ≤ W i j / 2)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, v i ≤ ∑ x, K i x * v x)
    (i : ι) : v i ≤ 0 := by
  have hb (u : ι) : ∑ x, K u x * (∑ j, W x j) ≤ (∑ j, W u j) / 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => hhalf u j
  simpa only [mul_zero,zero_mul] using
    compareColumn K (fun x => ∑ j, W x j) v hw hk hv hb 0
      (by simpa only [zero_mul,zero_add] using hs) i

/-- T.perturb without connectedness. No lower bound on the physical
imaginary part is required. -/
theorem perturbSparse {A : Matrix ι ι ℂ} {d : ι → ℂ} {W : ι → ι → ℝ}
    (ha : IsUnit A) (hp : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j)
    (hhalf : ∀ i j, ∑ x, W i x * ‖d x‖ * W x j ≤ W i j / 2) :
    IsUnit (A - diagonal d) ∧ ∀ i j, ‖(A - diagonal d)⁻¹ i j‖ ≤ 2 * W i j := by
  let K := fun i x => W i x * ‖d x‖
  have hk (i x : ι) : 0 ≤ K i x := mul_nonneg
    ((norm_nonneg _).trans (hp i x)) (norm_nonneg _)
  have hu : IsUnit (A - diagonal d) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    let f := u - v
    have hzero : (A - diagonal d) *ᵥ f = 0 := by
      rw [show f = u - v from rfl, Matrix.mulVec_sub, huv, sub_self]
    have hf : f = (A⁻¹ * diagonal d) *ᵥ f := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hzero
      rw [← Matrix.mulVec_mulVec, ← hzero, Matrix.mulVec_mulVec,
        A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp ha), Matrix.one_mulVec]
    apply sub_eq_zero.mp
    funext i
    refine norm_le_zero_iff.mp (sparse_absorption (row_pos ha hp) hk hhalf
      (fun y => ‖f y‖) (fun _ => norm_nonneg _) ?_ i)
    intro l
    conv_lhs => rw [hf]
    simp only [Matrix.mulVec,dotProduct,Matrix.mul_diagonal]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    simp only [Complex.norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hp l x) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨hu, ?_⟩
  intro i j
  let B := A - diagonal d
  let v := fun l => max 0 (‖B⁻¹ l j‖ - 2 * W l j)
  have hv (l : ι) : 0 ≤ v l := le_max_left _ _
  have hs (l : ι) : v l ≤ ∑ x, K l x * v x := by
    refine max_le (Finset.sum_nonneg fun x _ => mul_nonneg (hk l x) (hv x)) ?_
    have he : B - A = diagonal (-d) := by simp [B, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    have hd := diagonalDifferenceNorm ha hu he l j
    have hn := norm_sub_le (B⁻¹ l j - A⁻¹ l j) (-A⁻¹ l j)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_sub_rev] at hn
    have h₁ : ‖A⁻¹ l j - B⁻¹ l j‖ ≤ ∑ x, K l x * (v x + 2 * W x j) := by
      refine hd.trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Pi.neg_apply,norm_neg]
      have h₂ : ‖B⁻¹ x j‖ ≤ v x + 2 * W x j := sub_le_iff_le_add.mp (le_max_right _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hp l x) (norm_nonneg _))
        h₂ (norm_nonneg _) (hk l x)
    have h₂ : ∑ x, K l x * (2 * W x j) ≤ W l j := by
      have h := mul_le_mul_of_nonneg_left (hhalf l j) (by norm_num : (0:ℝ) ≤ 2)
      rw [Finset.mul_sum, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => by unfold K; ring)) h
    simp only [mul_add, Finset.sum_add_distrib] at h₁
    change ‖B⁻¹ l j‖ ≤ ‖A⁻¹ l j - B⁻¹ l j‖ + ‖A⁻¹ l j‖ at hn
    linarith only [h₁, h₂, hn, hp l j]
  exact sub_nonpos.mp ((le_max_right _ _).trans
    (sparse_absorption (row_pos ha hp) hk hhalf v hv hs i))

end Sparse


section CutEnvelope
variable {ι : Type*} [Fintype ι]

/-- A finite geometric certificate for a pair i,j. The cut set may include
all vertices of the cycle and the two legs, allowing repeated turns. When
i,j are in distinct components positive products never occur. -/
def CutEnvelope (W : ι → ι → ℝ) (C D : ℝ) : Prop :=
  ∀ i j, ∃ s : Finset ι, (s.card : ℝ) ≤ D ∧
    ∀ x, 0 < W i x * W x j → ∃ a ∈ s, W i x * W x j ≤ C * W i j * W a x ^ 2

/-- T.convolution. Only a bounded *set* of possible cuts is needed,
provided the kernel is dominated by a constant times a single walk. -/
theorem CutEnvelope.convolution {W : ι → ι → ℝ} {b : ι → ℝ} {C D M : ℝ}
    (p : CutEnvelope W C D) (hw : ∀ i j, 0 ≤ W i j)
    (hb : ∀ x, 0 ≤ b x) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hrow : ∀ a, ∑ x, b x * (W a x)^2 ≤ M) (i j : ι) :
    ∑ x, b x * W i x * W x j ≤ D * C * M * W i j := by
  obtain ⟨s,hsize,hcut⟩ := p i j
  have hn (x a : ι) : 0 ≤ C * W i j * (b x * (W a x)^2) :=
    mul_nonneg (mul_nonneg hc (hw _ _)) (mul_nonneg (hb _) (sq_nonneg _))
  calc
    _ ≤ ∑ x, ∑ a ∈ s, C * W i j * (b x * (W a x)^2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_assoc]
      by_cases hp : 0 < W i x * W x j
      · obtain ⟨a,ha,hx⟩ := hcut x hp
        refine (mul_le_mul_of_nonneg_left hx (hb x)).trans ?_
        exact le_trans (le_of_eq (by ring)) (Finset.single_le_sum (fun u _ => hn x u) ha)
      · exact (mul_nonpos_of_nonneg_of_nonpos (hb x) (le_of_not_gt hp)).trans
          (Finset.sum_nonneg fun a _ => hn x a)
    _ ≤ s.card * (C * W i j * M) := by
      rw [Finset.sum_comm]
      have h := Finset.sum_le_sum (s := s)
        (fun a _ => mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg hc (hw i j)))
      simpa only [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] using h
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsize
        (mul_nonneg (mul_nonneg hc (hw i j)) hm)).trans_eq (by ring)

end CutEnvelope
end RandomLift.Tree

namespace RandomLift.Local

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) (r : ℕ) (m : Physical H) (z : ℂ)

omit [Fintype V] in
theorem cut_hermitian (x y : Site V N) : (cutMatrix ω r x y).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp only [cutMatrix, Matrix.of_apply]
  simp only [and_comm]
  split
  · exact (adjacency_hermitian ω).apply i j
  · exact star_zero _

theorem ext_symm (x y : Site V N) (q : Weight V) : (ext ω r x y z q)⁻¹.IsSymm := by
  have ha : (cutMatrix ω r x y).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, cutMatrix, Matrix.of_apply]
    simp only [and_comm, (adjacency_symm ω).apply i j]
  unfold ext Tree.extension
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
    ha.eq, Matrix.diagonal_transpose]

/-- The padded physical matrix is invertible even for a disconnected
patch and without any degree or cycle restrictions. -/
theorem physical_unit (hz : 0 < z.im) (x y : Site V N) :
    IsUnit (ext ω r x y z (m.edge z)) := by
  let d := fun i => z + ∑ e ∈ slots ω r x y i, m.edge z e.1 e.2
  have hd (i : Site V N) : 0 < (d i).im := by
    simp only [d, Complex.add_im, Complex.im_sum]
    refine add_pos_of_pos_of_nonneg hz (Finset.sum_nonneg fun e he => ?_)
    obtain ⟨_,ht,he',_⟩ := Finset.mem_filter.mp he
    rw [ht]
    exact (m.epos z hz _ _ he').le
  apply matrix_isUnit_of_form
  intro u hu
  have hv (i : Site V N) :
      (star u i * (diagonal d *ᵥ u) i).im = (d i).im * ‖u i‖^2 := by
    have he : star u i * (diagonal d *ᵥ u) i = d i * ((‖u i‖^2 : ℝ) : ℂ) := by
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Complex.star_def,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      ring
    rw [he, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  change (star u ⬝ᵥ ((cutMatrix ω r x y - diagonal d) *ᵥ u)).im ≠ 0
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im,
    hermitian_form_real (cut_hermitian ω r x y), zero_sub, neg_ne_zero]
  simp only [dotProduct, Complex.im_sum, hv]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  have hs : 0 < ∑ j, (d j).im * ‖u j‖^2 := Finset.sum_pos'
    (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hd i) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
  exact hs.ne'

/-- Physical majorant and geometric input. All data refer to the physical
weight. The empirical masses and empirical invertibility are conclusions. -/
structure PathData (M C D : ℝ) where
  W : Site V N → Site V N → Site V N → Site V N → ℝ
  bound : ∀ x y i j, ‖(ext ω r x y z (m.edge z))⁻¹ i j‖ ≤ W x y i j
  diag : ∀ x, W x x x x ≤ M
  row : ∀ x y a, ∑ u, ((slots ω r x y u).card : ℝ) * (W x y a u)^2 ≤ M/4
  cuts : ∀ x y, Tree.CutEnvelope (W x y) C D


namespace PathData

variable {ω r m z} {M C D : ℝ} (p : PathData ω r m z M C D)
include p

theorem nonneg (x y i j : Site V N) : 0 ≤ p.W x y i j :=
  (norm_nonneg _).trans (p.bound x y i j)

/-- Compare any nearby field, including weights frozen on a different lift. -/
theorem compare_weights (q : Weight V) (hz : 0 < z.im) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : gap q (m.edge z) * (D*C*(M/4)) ≤ 1/2) (x y : Site V N) :
    IsUnit (ext ω r x y z q) ∧
      ∀ i j, ‖(ext ω r x y z q)⁻¹ i j‖ ≤ 2 * p.W x y i j := by
  let d := fun u => z - z + ∑ e ∈ slots ω r x y u, (q e.1 e.2 - m.edge z e.1 e.2)
  have hrel : ext ω r x y z q = ext ω r x y z (m.edge z) - diagonal d := by
    have h := Tree.extensionDifference (cutMatrix ω r x y) (slots ω r x y)
      (Function.uncurry q) (Function.uncurry (m.edge z)) z z
    change ext ω r x y z (m.edge z) - ext ω r x y z q = diagonal d at h
    rw [← h,sub_sub_cancel]
  rw [hrel]
  apply Tree.perturbSparse (physical_unit ω r m z hz x y) (p.bound x y)
  intro i j
  let b := fun u => ((slots ω r x y u).card : ℝ)
  have hconv := (p.cuts x y).convolution (p.nonneg x y) (b := b)
    (fun u => by unfold b; positivity) hC (show 0 ≤ M/4 by positivity) (p.row x y) i j
  have hr : 0 ≤ gap q (m.edge z) := (norm_nonneg _).trans (gap_entry q (m.edge z) x.1 y.1)
  calc
    _ ≤ gap q (m.edge z) * ∑ u, b u * p.W x y i u * p.W x y u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have h := Tree.slotVariation (slots ω r x y)
        (q := Function.uncurry q) (p := Function.uncurry (m.edge z))
        (fun e => gap_entry q (m.edge z) e.1 e.2) z z u
      have hd : ‖d u‖ ≤ b u * gap q (m.edge z) := by simpa [d,b] using h
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (p.nonneg x y i u))
        (p.nonneg x y u j)).trans_eq (by ring)
    _ ≤ gap q (m.edge z) * (D*C*(M/4) * p.W x y i j) :=
      mul_le_mul_of_nonneg_left hconv hr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hsmall (p.nonneg x y i j)).trans_eq (by ring)

theorem compare (hz : 0 < z.im) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : directed ω m z * (D*C*(M/4)) ≤ 1/2) (x y : Site V N) :
    IsUnit (ext ω r x y z (Qedge ω z)) ∧
      ∀ i j, ‖(ext ω r x y z (Qedge ω z))⁻¹ i j‖ ≤ 2 * p.W x y i j :=
  p.compare_weights (Qedge ω z) hz hM hC hsmall x y

theorem mass (x y : Site V N) (q : Weight V)
    (hq : ∀ i j, ‖(ext ω r x y z q)⁻¹ i j‖ ≤ 2 * p.W x y i j) :
    Mass ω r x y z q M := by
  have h (a : Site V N) : ∑ u, ((slots ω r x y u).card : ℝ) *
      ‖(ext ω r x y z q)⁻¹ a u‖^2 ≤ M := by
    refine (Tree.squareMass (b := fun u => ((slots ω r x y u).card : ℝ))
      (fun _ => by positivity) hq a).trans ?_
    linarith only [p.row x y a]
  refine ⟨h x, ?_⟩
  refine le_trans (le_of_eq ?_) (h y)
  exact Finset.sum_congr rfl fun u _ => by rw [(ext_symm ω r z x y q).apply y u]

theorem empirical_unit (hz : 0 < z.im) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : directed ω m z * (D*C*(M/4)) ≤ 1/2) (x y : Site V N) :
    IsUnit (ext ω r x y z (Qedge ω z)) :=
  (p.compare hz hM hC hsmall x y).1

theorem kernel (hz : 0 < z.im) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : directed ω m z * (D*C*(M/4)) ≤ 1/2) : Kernel ω r m z M where
  phys := physical_unit ω r m z hz
  mass x y := p.mass x y _ fun i j => (p.bound x y i j).trans (by linarith [p.nonneg x y i j])
  empirical x y := p.mass x y _ (p.compare hz hM hC hsmall x y).2
  diag x := (p.bound x x x x).trans (p.diag x)

end PathData

end RandomLift.Local

