import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local inverses on finite typed sets

The proofs quantify all losses, including the dependence on the number of
missing slots through its multiplicity function. For the perturbation step we
use a maximum principle for columns, avoiding infinite sums of matrices.
-/

noncomputable section

open Matrix Finset

namespace RandomLift.Tree

section Comparison

variable {ι : Type*} [Fintype ι]

/-- A weighted finite maximum principle. Its homogeneous case will rule out
a nontrivial kernel before the perturbed inverse is used. -/
theorem compareColumn (K : ι → ι → ℝ) (w v : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 ≤ K i j) (hv : ∀ i, 0 ≤ v i)
    (hrow : ∀ i, ∑ x, K i x * w x ≤ w i / 2)
    (a : ℝ) (h : ∀ i, v i ≤ a * w i + ∑ x, K i x * v x) :
    ∀ i, v i ≤ 2 * a * w i := by
  intro i
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image (univ : Finset ι)
    (fun x => v x / w x) ⟨i, mem_univ i⟩
  let t := v y / w y
  have ht : 0 ≤ t := div_nonneg (hv y) (hw y).le
  have hty : t * w y = v y := div_mul_cancel₀ _ (hw y).ne'
  have hb (x : ι) : v x ≤ t * w x := (div_le_iff₀ (hw x)).mp (hy x (mem_univ x))
  have hs : ∑ x, K y x * v x ≤ t * (w y / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow y) ht)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    exact (mul_le_mul_of_nonneg_left (hb x) (hK y x)).trans_eq (by ring)
  have hta : t ≤ 2 * a := by
    apply le_of_mul_le_mul_right _ (hw y)
    linarith only [hty, h y, hs]
  exact (hb i).trans (mul_le_mul_of_nonneg_right hta (hw i).le)

variable [DecidableEq ι]

/-- The usual inverse difference formula with both unit witnesses explicit. -/
theorem invDifference {A B : Matrix ι ι ℂ} (ha : IsUnit A) (hb : IsUnit B) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [mul_sub, sub_mul, A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp ha),
    one_mul, Matrix.mul_assoc, B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hb), mul_one]

theorem diagonalDifference {A B : Matrix ι ι ℂ} {d : ι → ℂ}
    (ha : IsUnit A) (hb : IsUnit B) (he : B - A = diagonal d) (i j : ι) :
    A⁻¹ i j - B⁻¹ i j = ∑ k, A⁻¹ i k * d k * B⁻¹ k j := by
  change (A⁻¹ - B⁻¹) i j = _
  rw [invDifference ha hb, he, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem diagonalDifferenceNorm {A B : Matrix ι ι ℂ} {d : ι → ℂ}
    (ha : IsUnit A) (hb : IsUnit B) (he : B - A = diagonal d) (i j : ι) :
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤ ∑ k, ‖A⁻¹ i k‖ * ‖d k‖ * ‖B⁻¹ k j‖ := by
  rw [diagonalDifference ha hb he]
  exact (norm_sum_le _ _).trans_eq (by simp only [Complex.norm_mul])

/-- Invertibility from control of a positive kernel. No accretivity is required
of the diagonal perturbation. -/
theorem perturbUnit {A : Matrix ι ι ℂ} {d : ι → ℂ} {W : ι → ι → ℝ}
    (ha : IsUnit A) (hw : ∀ i j, 0 < W i j)
    (hP : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j)
    (hhalf : ∀ i j, ∑ x, W i x * ‖d x‖ * W x j ≤ W i j / 2) :
    IsUnit (A - diagonal d) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let f := u - v
  have hzero : (A - diagonal d) *ᵥ f = 0 := by
    rw [show f = u - v from rfl, Matrix.mulVec_sub, huv, sub_self]
  have hf : f = (A⁻¹ * diagonal d) *ᵥ f := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hzero
    rw [← Matrix.mulVec_mulVec, ← hzero, Matrix.mulVec_mulVec,
      A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp ha), Matrix.one_mulVec]
  have hb (i : ι) : ‖f i‖ ≤ ∑ x, W i x * ‖d x‖ * ‖f x‖ := by
    conv_lhs => rw [hf]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    simp only [Complex.norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hP i x) (norm_nonneg _)) (norm_nonneg _)
  apply sub_eq_zero.mp
  funext j
  have hh := compareColumn (fun i x => W i x * ‖d x‖) (fun x => W x j)
    (fun x => ‖f x‖) (fun x => hw x j)
    (fun i x => mul_nonneg (hw i x).le (norm_nonneg _)) (fun _ => norm_nonneg _)
    (fun i => hhalf i j) 0 (by simpa only [zero_mul,zero_add] using hb) j
  exact norm_le_zero_iff.mp (by simpa using hh : ‖f j‖ ≤ 0)

/-- T.perturb. The kernel can absorb any constant in the physical majorant.
A connected one-cycle kernel is positive because every pair has a simple path. -/
theorem perturb {A : Matrix ι ι ℂ} {d : ι → ℂ} {W : ι → ι → ℝ}
    (ha : IsUnit A) (hw : ∀ i j, 0 < W i j)
    (hP : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j)
    (hhalf : ∀ i j, ∑ x, W i x * ‖d x‖ * W x j ≤ W i j / 2) :
    IsUnit (A - diagonal d) ∧ ∀ i j, ‖(A - diagonal d)⁻¹ i j‖ ≤ 2 * W i j := by
  let B := A - diagonal d
  have hu : IsUnit B := perturbUnit ha hw hP hhalf
  refine ⟨hu, ?_⟩
  intro i j
  have he : B - A = diagonal (-d) := by simp [B, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have h (l : ι) : ‖B⁻¹ l j‖ ≤ 1 * W l j + ∑ x, W l x * ‖d x‖ * ‖B⁻¹ x j‖ := by
    have hn := norm_sub_le (B⁻¹ l j - A⁻¹ l j) (-A⁻¹ l j)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, add_comm] at hn
    rw [one_mul]
    refine hn.trans (add_le_add (hP l j) ?_)
    rw [norm_sub_rev]
    refine (diagonalDifferenceNorm ha hu he l j).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Pi.neg_apply,norm_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hP l x) (norm_nonneg _)) (norm_nonneg _)
  have hc := compareColumn (fun l x => W l x * ‖d x‖) (fun x => W x j)
    (fun x => ‖B⁻¹ x j‖) (fun x => hw x j)
    (fun l x => mul_nonneg (hw l x).le (norm_nonneg _)) (fun _ => norm_nonneg _)
    (fun l => hhalf l j) 1 h i
  simpa only [mul_one] using hc



omit [DecidableEq ι] in
/-- Transfer an arbitrary weighted square-mass estimate from the kernel. -/
theorem squareMass {P : Matrix ι ι ℂ} {W : ι → ι → ℝ} {b : ι → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hp : ∀ i x, ‖P i x‖ ≤ 2 * W i x) (i : ι) :
    ∑ x, b x * ‖P i x‖ ^ 2 ≤ 4 * ∑ x, b x * (W i x) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg (P i x)) (hp i x) 2
  exact (mul_le_mul_of_nonneg_left h (hb x)).trans_eq (by ring)

/-- Lipschitz dependence on the weights. The local majorant D i j may
be chosen to be a constant times one plus the distance. -/
theorem perturbPair {A : Matrix ι ι ℂ} {d e : ι → ℂ} {W D : ι → ι → ℝ}
    {b : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : IsUnit A) (hw : ∀ i j, 0 < W i j)
    (hp : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j)
    (hd : ∀ i j, ∑ x, W i x * ‖d x‖ * W x j ≤ W i j / 2)
    (he : ∀ i j, ∑ x, W i x * ‖e x‖ * W x j ≤ W i j / 2)
    (hde : ∀ x, ‖d x - e x‖ ≤ b x * r)
    (hconv : ∀ i j, ∑ x, b x * W i x * W x j ≤ D i j * W i j) (i j : ι) :
    ‖(A - diagonal d)⁻¹ i j - (A - diagonal e)⁻¹ i j‖ ≤
      4 * r * (D i j * W i j) := by
  obtain ⟨ud, pd⟩ := perturb ha hw hp hd
  obtain ⟨ue, pe⟩ := perturb ha hw hp he
  have h : A - diagonal e - (A - diagonal d) = diagonal (d-e) := by
    rw [sub_sub_sub_cancel_left, Matrix.diagonal_sub]
    rfl
  refine (diagonalDifferenceNorm ud ue h i j).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hconv i j) (by positivity : 0 ≤ 4 * r))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h₁ := mul_le_mul (pd i k) (hde k) (norm_nonneg _) (by linarith [hw i k])
  have h₂ := mul_le_mul h₁ (pe k j) (norm_nonneg _) ((mul_nonneg
    (norm_nonneg _) (norm_nonneg _)).trans h₁)
  exact h₂.trans_eq (by ring)

/-- T.zchange. The two weighted mass estimates cost one half the sum of
their bounds, by Young's inequality. -/
theorem zchange {A B : Matrix ι ι ℂ} {d : ι → ℂ}
    {b : ι → ℝ} {r t C D : ℝ} (i j : ι)
    (ha : IsUnit A) (hb : IsUnit B) (he : B - A = diagonal d)
    (hn : ∀ x, 0 ≤ b x) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hd : ∀ x, ‖d x‖ ≤ b x * r + t)
    (ha₁ : ∑ x, b x * ‖A⁻¹ i x‖ ^ 2 ≤ C)
    (hb₁ : ∑ x, b x * ‖B⁻¹ x j‖ ^ 2 ≤ C)
    (ha₂ : ∑ x, ‖A⁻¹ i x‖ ^ 2 ≤ D)
    (hb₂ : ∑ x, ‖B⁻¹ x j‖ ^ 2 ≤ D) :
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤ r * C + t * D := by
  refine (diagonalDifferenceNorm ha hb he i j).trans ?_
  calc
    _ ≤ ∑ x, ((r/2) * (b x * ‖A⁻¹ i x‖ ^ 2 + b x * ‖B⁻¹ x j‖ ^ 2)
         + (t/2) * (‖A⁻¹ i x‖ ^ 2 + ‖B⁻¹ x j‖ ^ 2)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd x) (norm_nonneg _))
        (norm_nonneg _)).trans ?_
      have hx := mul_nonneg (add_nonneg (mul_nonneg (hn x) hr) ht)
        (sq_nonneg (‖A⁻¹ i x‖ - ‖B⁻¹ x j‖))
      linarith only [hx]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add ha₁ hb₁) (by positivity : 0 ≤ r / 2))
        (mul_le_mul_of_nonneg_left (add_le_add ha₂ hb₂) (by positivity : 0 ≤ t / 2))).trans_eq
          (by ring)

variable {E : Type*}

/-- T.extension. Weighting is attached to missing edge slots. -/
def extension (A : Matrix ι ι ℂ) (slots : ι → Finset E) (q : E → ℂ) (z : ℂ) :
    Matrix ι ι ℂ :=
  A - diagonal (fun i => z + ∑ e ∈ slots i, q e)

omit [Fintype ι] in
theorem extensionDifference (A : Matrix ι ι ℂ) (slots : ι → Finset E)
    (q p : E → ℂ) (z w : ℂ) :
    extension A slots p w - extension A slots q z =
      diagonal (fun i => z - w + ∑ e ∈ slots i, (q e - p e)) := by
  rw [extension, extension, sub_sub_sub_cancel_left, Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext i
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem slotVariation (slots : ι → Finset E) {q p : E → ℂ} {r : ℝ}
    (hq : ∀ e, ‖q e - p e‖ ≤ r) (z w : ℂ) (i : ι) :
    ‖z - w + ∑ e ∈ slots i, (q e - p e)‖ ≤ (slots i).card * r + ‖z - w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ le_rfl
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := slots i) (fun e _ => hq e))

/-- T.perturb, smallness condition with the slot multiplicity and the
maximum convolution loss separated from the input weight difference. -/
theorem weightedExtension {A : Matrix ι ι ℂ} {slots : ι → Finset E}
    {m q : E → ℂ} {z : ℂ} {W : ι → ι → ℝ} {r D : ℝ}
    (ha : IsUnit (extension A slots m z)) (hw : ∀ i j, 0 < W i j)
    (hp : ∀ i j, ‖(extension A slots m z)⁻¹ i j‖ ≤ W i j)
    (hconv : ∀ i j, ∑ x, ((slots x).card : ℝ) * W i x * W x j ≤ D * W i j)
    (hr : 0 ≤ r) (hq : ∀ e, ‖q e - m e‖ ≤ r) (hsmall : r * D ≤ 1/2) :
    IsUnit (extension A slots q z) ∧
      ∀ i j, ‖(extension A slots q z)⁻¹ i j‖ ≤ 2 * W i j := by
  let d := fun i => z - z + ∑ e ∈ slots i, (q e - m e)
  have hrel : extension A slots q z = extension A slots m z - diagonal d := by
    rw [← extensionDifference A slots q m z z, sub_sub_cancel]
  rw [hrel]
  apply perturb ha hw hp
  intro i j
  calc
    _ ≤ r * ∑ x, ((slots x).card : ℝ) * W i x * W x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hx : ‖d x‖ ≤ (slots x).card * r := by simpa [d] using slotVariation slots hq z z x
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (hw i x).le)
        (hw x j).le).trans_eq (by ring)
    _ ≤ r * (D * W i j) := mul_le_mul_of_nonneg_left (hconv i j) hr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hsmall (hw i j).le).trans_eq (by ring)

end Comparison


section Paths

variable {E : Type*}

/-- The data of the nonbacktracking recursion. -/
structure Branch (next : E → Finset E) (m : E → ℂ) (z : ℂ) : Prop where
  height : 0 < z.im
  upper : ∀ e, 0 < (m e).im
  dyson : ∀ e, -1 / m e = z + ∑ f ∈ next e, m f
  choices : ∀ e, 1 < (next e).card

/-- Normalization of the imaginary part from T.transition. -/
def potential (m : E → ℂ) (e : E) : ℝ := (m e).im / ‖m e‖ ^ 2

def probability (next : E → Finset E) (m : E → ℂ) (e f : E) : ℝ :=
  (m f).im / ∑ a ∈ next e, (m a).im

namespace Branch
variable {next : E → Finset E} {m : E → ℂ} {z : ℂ}
variable (h : Branch next m z)

include h

theorem norm_pos (e : E) : 0 < ‖m e‖ := by
  apply norm_pos_iff.mpr
  intro he
  have := h.upper e
  simp [he] at this

theorem potential_pos (e : E) : 0 < potential m e :=
  div_pos (h.upper _) (pow_pos (h.norm_pos _) _)

theorem transition (e : E) :
    potential m e = z.im + ∑ f ∈ next e, (m f).im := by
  have t := congrArg Complex.im (h.dyson e)
  simpa [potential, Complex.div_im, neg_div, Complex.normSq_eq_norm_sq, Complex.im_sum] using t

theorem norm_sq_mul_potential (e : E) : ‖m e‖ ^ 2 * potential m e = (m e).im :=
  mul_div_cancel₀ _ (pow_pos (h.norm_pos e) 2).ne'

theorem row (e : E) :
    ∑ f ∈ next e, ‖m f‖ ^ 2 * potential m f = potential m e - z.im := by
  rw [h.transition e, add_sub_cancel_left]
  simp only [h.norm_sq_mul_potential]

theorem denom (e : E) : 0 < ∑ f ∈ next e, (m f).im :=
  Finset.sum_pos (fun a _ => h.upper a)
    (Finset.card_pos.mp (lt_trans Nat.zero_lt_one (h.choices e)))

theorem stochastic (e : E) :
    ∑ f ∈ next e, probability next m e f = 1 := by
  simp only [probability, ← Finset.sum_div, div_self (h.denom e).ne']

theorem probability_pos (e f : E) : 0 < probability next m e f :=
  div_pos (h.upper f) (h.denom e)

/-- If the imaginary parts are within a fixed ratio, the lower bound here
is uniform despite possibly very small values of all the imaginary parts. -/
theorem prob_lower {δ : ℝ}
    (hl : ∀ e f g, f ∈ next e → g ∈ next e →
        ((next e).card : ℝ) * (δ * (m g).im) ≤ (m f).im)
    {e f : E} (hf : f ∈ next e) : δ ≤ probability next m e f := by
  rw [probability, le_div_iff₀ (h.denom e), Finset.mul_sum]
  have hs := Finset.sum_le_sum (s := next e)
    (fun g hg => hl e f g hf hg)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left hs
  exact_mod_cast lt_trans Nat.zero_lt_one (h.choices e)

theorem prob_upper {δ : ℝ}
    (hl : ∀ e f, f ∈ next e → δ ≤ probability next m e f)
    {e f : E} (hf : f ∈ next e) : probability next m e f ≤ 1 - δ := by
  classical
  obtain ⟨g,hg,hgf⟩ := Finset.exists_ne_of_one_lt_card (h.choices e) f
  have hs : ∑ x ∈ ({g,f} : Finset E), probability next m e x ≤
      ∑ x ∈ next e, probability next m e x :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro a hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hg
      · exact hf)
      (fun x _ _ => (h.probability_pos e x).le)
  rw [Finset.sum_pair hgf, h.stochastic e] at hs
  linarith only [hl e g hg, hs]

theorem step {δ : ℝ} (hl : ∀ e f, f ∈ next e → δ ≤ probability next m e f)
    {e f : E} (hf : f ∈ next e) :
    ‖m f‖ ^ 2 * potential m f ≤ (1-δ) * potential m e := by
  rw [h.norm_sq_mul_potential, h.transition]
  have hu := h.prob_upper hl hf
  have hδ := (h.probability_pos e f).le.trans hu
  rw [probability, div_le_iff₀ (h.denom e)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left h.height.le) hδ)

/-- A spectral-radius estimate in eigenvector form. This uses the
imaginary-part normalization and does not require a Perron eigenvector. -/
theorem eigenvalue_bound {K : ℝ} (hK : 0 < K) (hv : ∀ e, potential m e ≤ K)
    {u : E → ℂ} {eigen : ℂ}
    (heig : ∀ e, (∑ f ∈ next e, ((‖m f‖ ^ 2 : ℝ) : ℂ) * u f) = eigen * u e)
    [Fintype E] (hu : ∃ e, u e ≠ 0) :
    ‖eigen‖ ≤ 1 - z.im / K := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image (univ : Finset E)
    (fun i => ‖u i‖ / potential m i) ⟨a, mem_univ a⟩
  let t := ‖u y‖ / potential m y
  have ht : 0 < t :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr ha) (h.potential_pos a))
      (hy a (mem_univ a))
  have hty : t * potential m y = ‖u y‖ := div_mul_cancel₀ _ (h.potential_pos y).ne'
  have hf (f : E) : ‖u f‖ ≤ t * potential m f :=
    (div_le_iff₀ (h.potential_pos f)).mp (hy f (mem_univ f))
  have hi : ‖eigen‖ * ‖u y‖ ≤ t * (potential m y - z.im) := by
    rw [← Complex.norm_mul, ← heig y, ← h.row, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hf x) (sq_nonneg _)).trans_eq (by ring)
  have htop : 0 < ‖u y‖ := hty ▸ mul_pos ht (h.potential_pos y)
  apply le_of_mul_le_mul_right _ htop
  refine hi.trans ?_
  rw [← hty]
  have hx : z.im / K * potential m y ≤ z.im := by
    exact (mul_le_mul_of_nonneg_left (hv y) (div_pos h.height hK).le).trans_eq
      (div_mul_cancel₀ z.im hK.ne')
  linarith only [mul_le_mul_of_nonneg_left hx ht.le]

/-- A list stores the successors, so the initial type is not charged twice. -/
def admissible (next : E → Finset E) : E → List E → Prop
  | _, [] => True
  | e, f :: p => f ∈ next e ∧ admissible next f p

def last (e : E) : List E → E
  | [] => e
  | f :: p => last f p

def weight (m : E → ℂ) : List E → ℂ
  | [] => 1
  | f :: p => -m f * weight m p

/-- T.paths, pointwise exponential bound with the terminal potential
retained. Dividing by it gives the uniform bound using comparability. -/
theorem decay {δ : ℝ} (hδ : δ ≤ 1)
    (hl : ∀ e f, f ∈ next e → δ ≤ probability next m e f)
    (e : E) (p : List E) (hp : admissible next e p) :
    ‖weight m p‖ ^ 2 * potential m (last e p) ≤
      (1 - δ) ^ p.length * potential m e := by
  induction p generalizing e with
  | nil => simp [weight,last]
  | cons f p ih =>
    obtain ⟨hf,hp'⟩ := hp
    simp only [weight,last,List.length_cons,Complex.norm_mul,norm_neg,mul_pow,pow_succ]
    calc
      _ = ‖m f‖ ^ 2 * (‖weight m p‖ ^ 2 * potential m (last f p)) := by ring
      _ ≤ ‖m f‖ ^ 2 * ((1-δ)^p.length * potential m f) :=
        mul_le_mul_of_nonneg_left (ih f hp') (sq_nonneg _)
      _ = (1-δ)^p.length * (‖m f‖ ^ 2 * potential m f) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h.step hl hf)
        (pow_nonneg (sub_nonneg.mpr hδ) p.length)).trans_eq (by ring)

end Branch
end Paths


section Mass

variable {E ι : Type*}

/-- A state remembers the last directed edge as well as the current vertex.
The finite sets of available directions have one child per retained type. -/
structure Unfolding (E ι : Type*) (next : E → Finset E) where
  previous : ι → E
  kept : ι → Finset E
  child : ι → E → ι
  subset : ∀ x, kept x ⊆ next (previous x)
  correct : ∀ x f, f ∈ kept x → previous (child x f) = f

namespace Unfolding
variable {next : E → Finset E} (F : Unfolding E ι next)
variable {m : E → ℂ} {z : ℂ}

def massStep (m : E → ℂ) (f : ι → ℝ) (x : ι) : ℝ :=
  ∑ e ∈ F.kept x, ‖m e‖ ^ 2 * f (F.child x e)

/-- Uₖ(x) is the total squared path weight of all continuations of
length k from state x. -/
def layer (m : E → ℂ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => F.massStep m (layer m n)

variable [DecidableEq E]

def missing (x : ι) : ℝ := ((next (F.previous x) \ F.kept x).card : ℝ)

/-- Total stopped mass, including all lengths up to n and multiplicities
of missing directions at the final vertex. -/
def stopped (m : E → ℂ) : ℕ → ι → ℝ
  | 0 => F.missing
  | n+1 => fun x => F.missing x + F.massStep m (stopped m n) x

theorem budget (h : Branch next m z) {c : ℝ} (hl : ∀ e, c ≤ (m e).im) (x : ι) :
    c * F.missing x + F.massStep m (fun y => potential m (F.previous y)) x
      ≤ potential m (F.previous x) - z.im := by
  rw [h.transition, add_sub_cancel_left, ← Finset.sum_sdiff (F.subset x)]
  refine add_le_add ?_ ?_
  · simpa [missing, mul_comm] using
      (Finset.sum_le_sum (s := next (F.previous x) \ F.kept x) (fun e _ => hl e))
  · exact le_of_eq (Finset.sum_congr rfl fun e he => by
      simp only [F.correct x e he, h.norm_sq_mul_potential])

omit [DecidableEq E] in
theorem step_monotone {u v : ι → ℝ} (hv : ∀ y, u y ≤ v y) (x : ι) :
    F.massStep m u x ≤ F.massStep m v x :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hv _) (sq_nonneg _)

omit [DecidableEq E] in
theorem scale_step (f : ι → ℝ) (c : ℝ) (x : ι) :
    c * F.massStep m f x = F.massStep m (fun y => c * f y) x := by
  simp only [massStep, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq E] in
theorem step_nonneg {f : ι → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ι) :
    0 ≤ F.massStep m f x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hf _)

omit [DecidableEq E] in
theorem layer_bound (h : Branch next m z)
    {c : ℝ} (hl : ∀ e, c ≤ potential m e) (n : ℕ) (x : ι) :
    c * F.layer m n x ≤ potential m (F.previous x) := by
  classical
  induction n generalizing x with
  | zero => simpa only [layer, mul_one] using hl (F.previous x)
  | succ n ih =>
    rw [layer, scale_step]
    have hb := F.budget h (c := 0) (fun e => (h.upper e).le) x
    rw [zero_mul,zero_add] at hb
    exact (F.step_monotone ih x).trans (hb.trans (sub_le_self _ h.height.le))

theorem stopped_bound (h : Branch next m z)
    {c : ℝ} (hl : ∀ e, c ≤ (m e).im) (n : ℕ) (x : ι) :
    c * F.stopped m n x ≤ potential m (F.previous x) := by
  induction n generalizing x with
  | zero =>
    rw [stopped]
    have hn := F.step_nonneg (m := m) (fun y => (h.potential_pos (F.previous y)).le) x
    exact (le_add_of_nonneg_right hn).trans
      ((F.budget h hl x).trans (sub_le_self _ h.height.le))
  | succ n ih =>
    rw [stopped,mul_add,scale_step]
    exact (add_le_add le_rfl (F.step_monotone ih x)).trans
      ((F.budget h hl x).trans (sub_le_self _ h.height.le))

end Unfolding

end Mass

section Convolution

variable {ι : Type*} [Fintype ι]

/-- T.convolution for a singly connected region. The factorization follows by
cutting the two paths at their common projection to the geodesic. -/
theorem convolution {W : ι → ι → ℝ} {b : ι → ℝ} {B C : ℝ} {i j : ι}
    (path : Finset ι) (hw : ∀ x y, 0 ≤ W x y) (hb : ∀ x, 0 ≤ b x)
    (hc : 0 ≤ C) (hrev : ∀ x y, W x y ≤ C * W y x)
    (hmass : ∀ a, ∑ x, b x * (W a x)^2 ≤ B)
    (hcut : ∀ x, ∃ a ∈ path, W i x * W x j =
      W i j * (W a x * W x a)) :
    ∑ x, b x * W i x * W x j ≤ path.card * (W i j * C * B) := by
  calc
    _ ≤ ∑ x, ∑ a ∈ path, W i j * C * (b x * (W a x)^2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨a,ha,hax⟩ := hcut x
      rw [mul_assoc, hax]
      have h₁ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hrev x a) (hw a x)) (hw i j)) (hb x)
      refine h₁.trans ?_
      have hne : ∀ a ∈ path, 0 ≤ W i j * C * (b x * W a x ^ 2) :=
        fun y _ => mul_nonneg (mul_nonneg (hw _ _) hc) (mul_nonneg (hb _) (sq_nonneg _))
      exact le_trans (le_of_eq (by ring)) (Finset.single_le_sum hne ha)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      have h := Finset.sum_le_sum (s := path)
        (fun a _ => mul_le_mul_of_nonneg_left (hmass a) (mul_nonneg (hw i j) hc))
      simpa only [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] using h

end Convolution


section Physical

/-- Suppress immediate reversals in a single edge term. Here a and b
are the two oriented cavity values, c is the vertex value, s and t are
the parts of the two sums using this edge as their last step. -/
theorem lastEdge {a b c u v s t : ℂ} (ha : a ≠ 0)
    (hc : 1 / c = 1 / a - b) (hs : s = -a * (u - t)) (ht : t = -b * (v - s)) :
    u = -b * v - s * (1 / c) := by
  rw [hc]
  have hx : s * (1 / a) = -(u - t) := by
    rw [hs]
    field_simp
    ring
  rw [mul_sub, hx, ht]
  ring

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- T.bound, the finite last-edge summation identity. One can verify the
proposed Green matrix by the two local recurrences rather than invoking
an infinite-cover resolvent formula. The data are the incoming partial
sums, the sum of all continuations at a vertex, and the physical weights. -/
theorem verifyPhysical
    (A G : Matrix ι ι ℂ) (slots : ι → Finset E) (q : E → ℂ) (z : ℂ)
    (nbr : ι → Finset ι) (m : ι → ℂ) (a : ι → ι → ℂ) (inc : ι → ι → ι → ℂ)
    (hA : ∀ u j, A u j = if u ∈ nbr j then 1 else 0)
    (hsymm : ∀ u j, u ∈ nbr j → j ∈ nbr u)
    (hm : ∀ j, m j ≠ 0) (ha : ∀ u j, u ∈ nbr j → a u j ≠ 0)
    (hv : ∀ j, -(z + ∑ e ∈ slots j, q e) = 1 / m j + ∑ u ∈ nbr j, a j u)
    (hc : ∀ u j, u ∈ nbr j → 1 / m j = 1 / a u j - a j u)
    (hinc : ∀ i j u, u ∈ nbr j → inc i j u = -a u j * (G i u - inc i u j))
    (hsum : ∀ i j, G i j - ∑ u ∈ nbr j, inc i j u = if i = j then m j else 0) :
    IsUnit (extension A slots q z) ∧ (extension A slots q z)⁻¹ = G := by
  have hid : G * extension A slots q z = 1 := by
    ext i j
    have hx : (G * A) i j = ∑ u ∈ nbr j, G i u := by
      simp only [Matrix.mul_apply, hA, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      simp
    have he : ∀ u ∈ nbr j, G i u = -a j u * G i j - inc i j u * (1 / m j) :=
      fun u hu => lastEdge (ha u j hu) (hc u j hu) (hinc i j u hu)
        (hinc i u j (hsymm u j hu))
    rw [extension, mul_sub, Matrix.sub_apply, hx, Matrix.mul_diagonal,
      sub_eq_add_neg, ← mul_neg, hv, Finset.sum_congr rfl he,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
    calc
      _ = (G i j - ∑ u ∈ nbr j, inc i j u) * (1 / m j) := by ring
      _ = _ := by
        rw [hsum, Matrix.one_apply]
        split
        · exact mul_one_div_cancel (hm j)
        · exact zero_mul _
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hid),
    Matrix.inv_eq_left_inv hid⟩

/-- Rooted approximate column of a finite typed tree. These equations are
obtained by grouping the parent's term and the child terms in each row.
They are independent of any invertibility of the extension. -/
theorem rootedDefect
    (A : Matrix ι ι ℂ) (slots : ι → Finset E) (q : E → ℂ) (z : ℂ)
    (next : E → Finset E) (r : ι) (edge : ι → E) (rev : E → E)
    (parent : ι → ι) (children : ι → Finset ι) (v : ι → ℂ)
    (hq : ∀ e, q e ≠ 0)
    (hd : 1 - q (edge r) * q (rev (edge r)) ≠ 0)
    (ha : ∀ i, (A *ᵥ v) i =
      (if i = r then 0 else v (parent i)) + ∑ j ∈ children i, v j)
    (hchild : ∀ i j, j ∈ children i → v j = -q (edge j) * v i)
    (hpar : ∀ i, i ≠ r → v i = -q (edge i) * v (parent i))
    (hroot : v r = q (edge r) / (1 - q (edge r) * q (rev (edge r))))
    (hpartition : ∀ i, (∑ e ∈ slots i, q e) + (∑ j ∈ children i, q (edge j)) =
      (∑ f ∈ next (edge i), q f) + if i = r then q (rev (edge i)) else 0) (i : ι) :
    (extension A slots q z *ᵥ v) i =
      (if i = r then 1 else 0) +
        (-1/q (edge i) - z - ∑ f ∈ next (edge i), q f) * v i := by
  have hdiag (b : ι → ℂ) : (diagonal b *ᵥ v) i = b i * v i := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [extension, Matrix.sub_mulVec, Pi.sub_apply, ha, hdiag,
    Finset.sum_congr rfl (hchild i), ← Finset.sum_mul, Finset.sum_neg_distrib]
  have hpart := hpartition i
  by_cases hi : i = r
  · subst i
    rw [if_pos rfl] at hpart
    rw [if_pos rfl, if_pos rfl]
    have he : (1 / q (edge r) - q (rev (edge r))) * v r = 1 := by
      rw [hroot]
      field_simp [hq,hd]
    rw [neg_div]
    linear_combination -v r * hpart + he
  · rw [if_neg hi, if_neg hi]
    rw [if_neg hi, add_zero] at hpart
    have he : 1 / q (edge i) * v i = -v (parent i) := by
      rw [hpar i hi]
      field_simp [hq]
      ring
    rw [neg_div]
    linear_combination -v i * hpart + he

/-- T.fixed. The exact complex error formula requires neither an order
on the entries nor a Hermitian assumption on the inverse. -/
theorem rootError {H : Matrix ι ι ℂ} (hu : IsUnit H) (r : ι) (v R : ι → ℂ)
    (hd : ∀ i, (H *ᵥ v) i = (if i = r then 1 else 0) + R i * v i) :
    H⁻¹ r r - v r = -∑ x, H⁻¹ r x * R x * v x := by
  have hv : v r = H⁻¹ r r + ∑ x, H⁻¹ r x * R x * v x := by
    calc
      _ = (H⁻¹ *ᵥ (H *ᵥ v)) r := by
        rw [Matrix.mulVec_mulVec, H.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hu),
          Matrix.one_mulVec]
      _ = _ := by
        rw [show (H⁻¹ *ᵥ (H *ᵥ v)) r = ∑ x, H⁻¹ r x * (H *ᵥ v) x from rfl]
        simp [hd, mul_add, mul_ite, Finset.sum_add_distrib, mul_assoc]
  rw [hv]
  ring

theorem rootErrorBound {H : Matrix ι ι ℂ} (hu : IsUnit H) (r : ι) (v R : ι → ℂ)
    (hd : ∀ i, (H *ᵥ v) i = (if i = r then 1 else 0) + R i * v i)
    {c b : ℝ} (hc : 0 ≤ c) (hR : ∀ x, ‖R x‖ ≤ c)
    (hrow : ∑ x, ‖H⁻¹ r x‖ ^ 2 ≤ b) (hcol : ∑ x, ‖v x‖ ^ 2 ≤ b) :
    ‖H⁻¹ r r - v r‖ ≤ c * b := by
  rw [rootError hu r v R hd, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, c / 2 * (‖H⁻¹ r x‖ ^ 2 + ‖v x‖ ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hR x) (norm_nonneg _)) (norm_nonneg _)).trans ?_
      linarith only [mul_nonneg hc (sq_nonneg (‖H⁻¹ r x‖ - ‖v x‖))]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hrow hcol)
        (by positivity : 0 ≤ c / 2)).trans_eq (by ring)

end Physical



section Cavity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reopen the slot at r that was filled with weight t. -/
def expose (A : Matrix ι ι ℂ) (r : ι) (t : ℂ) :=
  A + diagonal (fun i => if i = r then t else 0)

/-- T.fixed. Exact one-slot update, including the unit claim. -/
theorem expose_inverse {A : Matrix ι ι ℂ} (r : ι) (t : ℂ)
    (ha : IsUnit A) (hd : 1 + t * A⁻¹ r r ≠ 0) :
    IsUnit (expose A r t) ∧ (expose A r t)⁻¹ r r = A⁻¹ r r / (1 + t * A⁻¹ r r) := by
  let d := fun i => if i = r then t else 0
  have hu : IsUnit (expose A r t) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    let f := u - v
    have hzero : (A + diagonal d) *ᵥ f = 0 := by
      change expose A r t *ᵥ (u - v) = 0
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hf : f + (A⁻¹ * diagonal d) *ᵥ f = 0 := by
      have hz := congrArg (fun a => A⁻¹ *ᵥ a) hzero
      dsimp only at hz
      rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.add_mulVec, Matrix.mulVec_zero,
        A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp ha), Matrix.one_mulVec] at hz
      exact hz
    have he (i : ι) : f i + A⁻¹ i r * t * f r = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, d, mul_ite, ite_mul]
        using congrFun hf i
    have hr : f r = 0 := by
      apply (mul_eq_zero.mp (show (1 + t * A⁻¹ r r) * f r = 0 from ?_)).resolve_left hd
      linear_combination he r
    apply sub_eq_zero.mp
    funext i
    simpa [hr] using he i
  refine ⟨hu, (eq_div_iff hd).mpr ?_⟩
  have hx : expose A r t - A = diagonal d := add_sub_cancel_left _ _
  have h := diagonalDifference ha hu hx r r
  simp [d, mul_ite, ite_mul] at h
  linear_combination -h

/-- The exact numerator in the exposed cavity error. -/
theorem cavity_error {g a b : ℂ} (hd : 1 - a*b ≠ 0) (hg : 1 + b*g ≠ 0) :
    g / (1 + b*g) - a = (1 - a*b) * (g - a/(1-a*b)) / (1 + b*g) := by
  field_simp
  ring

/-- T.fixed with an explicit smallness condition only on the root error.
The output gives the denominator bound, invertibility and cavity estimate. -/
theorem exposed_bound {A : Matrix ι ι ℂ} (r : ι) (a b : ℂ)
    {err c : ℝ} (hc : 0 < c) (ha : IsUnit A) (hd : 1 - a*b ≠ 0)
    (hlower : 2*c ≤ ‖1 / (1 - a*b)‖) (hsmall : ‖b‖ * err ≤ c)
    (hroot : ‖A⁻¹ r r - a / (1 - a*b)‖ ≤ err) :
    c ≤ ‖1 + b * A⁻¹ r r‖ ∧ IsUnit (expose A r b) ∧
    ‖(expose A r b)⁻¹ r r - a‖ ≤ ‖1 - a*b‖ * err / c := by
  have hg : c ≤ ‖1 + b * A⁻¹ r r‖ := by
    have h : 1 / (1 - a*b) = (1 + b * A⁻¹ r r) - b * (A⁻¹ r r - a/(1-a*b)) := by
      field_simp
      ring
    rw [h] at hlower
    have hb := hlower.trans (norm_sub_le _ _)
    rw [norm_mul] at hb
    linarith only [hb, (mul_le_mul_of_nonneg_left hroot (norm_nonneg b)).trans hsmall]
  have hne := norm_pos_iff.mp (hc.trans_le hg)
  obtain ⟨hu,he⟩ := expose_inverse r b ha hne
  refine ⟨hg, hu, ?_⟩
  rw [he,cavity_error hd hne, norm_div, norm_mul]
  exact div_le_div₀ (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hroot))
    (mul_le_mul_of_nonneg_left hroot (norm_nonneg _)) hc hg

end Cavity


section Localization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- T.cut. A support of size two and entry bounds C β^r at each endpoint
give the cost 4 M C² β^(2r). -/
theorem cut {A B : Matrix ι ι ℂ} (i j : ι) (s : Finset ι) {M c : ℝ}
    (ha : IsUnit A) (hb : IsUnit B)
    (hsupp : ∀ x y, (B - A) x y ≠ 0 → x ∈ s ∧ y ∈ s)
    (hM : ∀ x ∈ s, ∀ y ∈ s, ‖(B - A) x y‖ ≤ M)
    (hleft : ∀ x ∈ s, ‖A⁻¹ i x‖ ≤ c)
    (hright : ∀ y ∈ s, ‖B⁻¹ y j‖ ≤ c) :
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤ (s.card : ℝ)^2 * M * c^2 := by
  let f := fun y x => A⁻¹ i x * (B-A) x y * B⁻¹ y j
  have he : A⁻¹ i j - B⁻¹ i j = ∑ y ∈ s, ∑ x ∈ s, f y x := by
    change (A⁻¹ - B⁻¹) i j = _
    rw [invDifference ha hb, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    calc
      _ = ∑ y ∈ s, ∑ x, f y x := by
        symm
        apply Finset.sum_subset (s.subset_univ)
        intro y _ hy
        refine Finset.sum_eq_zero fun x _ => ?_
        have hz : (B-A) x y = 0 := by
          exact Classical.byContradiction fun hn => hy (hsupp x y hn).2
        simp only [f,hz,mul_zero,zero_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        symm
        apply Finset.sum_subset (s.subset_univ)
        intro x _ hx
        have hz : (B-A) x y = 0 := by
          exact Classical.byContradiction fun hn => hx (hsupp x y hn).1
        simp only [f,hz,mul_zero,zero_mul]
  rw [he]
  calc
    _ ≤ ∑ _y ∈ s, ∑ _x ∈ s, c*M*c := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      simp only [f,norm_mul]
      have h := mul_le_mul (hleft x hx) (hM x hx y hy) (norm_nonneg _)
        ((norm_nonneg _).trans (hleft x hx))
      exact mul_le_mul h (hright y hy) (norm_nonneg _)
        ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end Localization


section Variation

variable {E : Type*} {next : E → Finset E}
variable {m n : E → ℂ} {z w : ℂ}

def overlap (a b : ℂ) : ℝ := Real.sqrt a.im * Real.sqrt b.im

theorem overlap_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) : 0 < overlap a b :=
  mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)

private theorem row_sqrt {a : ℂ} (ha : 0 < a.im) {s : Finset E}
    (h : -1 / a = z + ∑ f ∈ s, m f) :
    ‖a‖ * Real.sqrt (z.im + ∑ f ∈ s, (m f).im) = Real.sqrt a.im := by
  have hne : a ≠ 0 := fun he => by simp [he] at ha
  have hpot : a.im / ‖a‖ ^ 2 = z.im + ∑ f ∈ s, (m f).im := by
    simpa [Complex.div_im, neg_div, Complex.normSq_eq_norm_sq, Complex.im_sum]
      using congrArg Complex.im h
  rw [← hpot, Real.sqrt_div ha.le, Real.sqrt_sq (norm_nonneg _), mul_div_cancel₀ _
    (norm_pos_iff.mpr hne).ne']

theorem Branch.overlap_step (hm : Branch next m z) (hn : Branch next n w)
    {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) {s : Finset E}
    (hma : -1 / a = z + ∑ f ∈ s, m f) (hnb : -1 / b = w + ∑ f ∈ s, n f) :
    ‖a‖ * ‖b‖ * (overlap z w + ∑ f ∈ s, overlap (m f) (n f)) ≤ overlap a b := by
  let u := fun i : Option E => i.elim z.im (fun f => (m f).im)
  let v := fun i : Option E => i.elim w.im (fun f => (n f).im)
  have hu : ∀ i, 0 ≤ u i := by
    rintro (_|i)
    · exact hm.height.le
    · exact (hm.upper i).le
  have hv : ∀ i, 0 ≤ v i := by
    rintro (_|i)
    · exact hn.height.le
    · exact (hn.upper i).le
  have h := Real.sum_sqrt_mul_sqrt_le (insertNone s) hu hv
  simp only [sum_insertNone, u, v, Option.elim] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg a)
    (norm_nonneg b))).trans_eq ?_
  unfold overlap
  rw [mul_mul_mul_comm, row_sqrt ha hma, row_sqrt hb hnb]

private theorem difference_step {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    {s : Finset E} (hma : -1 / a = z + ∑ f ∈ s, m f)
    (hnb : -1 / b = w + ∑ f ∈ s, n f) {t : ℝ}
    (hf : ∀ f, ‖m f - n f‖ ≤ t * overlap (m f) (n f)) :
    ‖a - b‖ ≤ ‖a‖ * ‖b‖ * (‖z - w‖ + t * ∑ f ∈ s, overlap (m f) (n f)) := by
  have hane : a ≠ 0 := fun he => by simp [he] at ha
  have hbne : b ≠ 0 := fun he => by simp [he] at hb
  have he : a - b = a*b * (z - w + ∑ f ∈ s, (m f - n f)) := by
    rw [Finset.sum_sub_distrib, sub_add_sub_comm, ← hma, ← hnb]
    field_simp
    ring
  rw [he,norm_mul,norm_mul, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => hf f))

/-- T.variation from finite Dyson equations alone. The maximum is taken
over the common directed type set with weight √(Im m · Im n). -/
theorem Branch.variation [Fintype E] (hm : Branch next m z) (hn : Branch next n w) (e : E) :
    ‖m e - n e‖ ≤ ‖z-w‖ / overlap z w * overlap (m e) (n e) := by
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image (univ : Finset E)
    (fun i => ‖m i - n i‖ / overlap (m i) (n i)) ⟨e, mem_univ e⟩
  let t := ‖m y - n y‖ / overlap (m y) (n y)
  have hp (x : E) := overlap_pos (hm.upper x) (hn.upper x)
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) (hp y).le
  have hty : t * overlap (m y) (n y) = ‖m y - n y‖ := div_mul_cancel₀ _ (hp y).ne'
  have hf (f : E) : ‖m f - n f‖ ≤ t * overlap (m f) (n f) :=
    (div_le_iff₀ (hp f)).mp (hy f (mem_univ f))
  have hv := hm.overlap_step hn (hm.upper y) (hn.upper y) (hm.dyson y) (hn.dyson y)
  have hd := difference_step (hm.upper y) (hn.upper y) (hm.dyson y) (hn.dyson y) hf
  have hbound : t ≤ ‖z-w‖ / overlap z w := by
    rw [le_div_iff₀ (overlap_pos hm.height hn.height)]
    apply le_of_mul_le_mul_left _ (mul_pos (hm.norm_pos y) (hn.norm_pos y))
    linarith only [hty, hd, mul_le_mul_of_nonneg_left hv ht]
  exact (hf e).trans (mul_le_mul_of_nonneg_right hbound (hp e).le)

theorem Branch.vertex_variation [Fintype E] (hm : Branch next m z) (hn : Branch next n w)
    {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) {s : Finset E}
    (hma : -1 / a = z + ∑ f ∈ s, m f) (hnb : -1 / b = w + ∑ f ∈ s, n f) :
    ‖a - b‖ ≤ ‖z-w‖ / overlap z w * overlap a b := by
  have hv := hm.overlap_step hn ha hb hma hnb
  have hp := overlap_pos hm.height hn.height
  refine (difference_step ha hb hma hnb (hm.variation hn)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv
    (div_nonneg (norm_nonneg (z-w)) hp.le))
  rw [mul_left_comm, mul_add (‖z-w‖ / overlap z w), div_mul_cancel₀ _ hp.ne']

theorem Branch.unique [Fintype E] (hm : Branch next m z) (hn : Branch next n z) :
    m = n := by
  funext e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hm.variation hn e))

end Variation

end RandomLift.Tree

