import RandomLift.Full.Ideal
import RandomLift.Full.Boundary
import Mathlib.Tactic.Abel

/-!
# Derive the switched interior from the old compression

The outside indices ν need only contain the sampled exterior ends. The
operator being inverted on ν ⊕ κ is the inverse of a principal restriction
of the Green matrix. In particular it need not equal a principal restriction
of the adjacency shift. All exterior interaction errors below come from
the old Green matrix.
-/
noncomputable section
open Finset Matrix RandomLift.Blocks
open scoped Matrix.L2OpNorm
namespace RandomLift.Boundary

variable {ι α κ ν Ω : Type*} [Fintype ι] [Fintype α] [Fintype κ] [Fintype ν] [Fintype Ω]
    [DecidableEq ι] [DecidableEq α] [DecidableEq κ] [DecidableEq ν] [DecidableEq Ω]

section Incidence

/-- Active adjacency on all original endpoint coordinates. Tails may
repeat. -/
def edges (v w : ι → Ω) : Matrix Ω Ω ℂ :=
  inc v * (inc w)ᵀ + inc w * (inc v)ᵀ

omit [Fintype Ω] [DecidableEq ι] [Fintype ι] in
theorem compose_inc (f : ν → Ω) (v : ι → ν) : inc (f ∘ v) = inc f * inc v := by
  rw [mul_inc]
  rfl

omit [Fintype Ω] [DecidableEq ι] in
theorem compose_edges (f : ν → Ω) (v w : ι → ν) :
    edges (f ∘ v) (f ∘ w) = inc f * edges v w * (inc f)ᵀ := by
  simp only [edges, compose_inc, Matrix.transpose_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]

/-- The original interior endpoint has slot a. The terminals all lie
in the exterior. -/
def target (g : ι × α → ν) (σ : ι → Equiv.Perm α) : ι × α → ν ⊕ κ :=
  fun u => .inl (g (u.1, σ u.1 u.2))

def activated (v : ι × α → ν ⊕ κ) (g : ι × α → ν) (σ : ι → Equiv.Perm α) :=
  edges v (target g σ)

omit [DecidableEq ι] [DecidableEq α] [Fintype ν] [Fintype κ] in
theorem cross_block {v : ι × α → ν ⊕ κ} {g : ι × α → ν} {tail : ι → κ} {a : α}
    (hv : ∀ i b x, v (i,b) = Sum.inr x ↔ b = a ∧ tail i = x)
    (σ : ι → Equiv.Perm α) :
    let F := inc (g ∘ pick a σ)
    (activated v g σ).toBlocks₁₂ = F * (inc tail)ᵀ ∧
    (activated v g σ).toBlocks₂₁ = inc tail * Fᵀ ∧
    (activated v g σ).toBlocks₂₂ = 0 := by
  have h₁ (y : ν) (x : κ) : activated v g σ (.inl y) (.inr x) =
      (inc (g ∘ pick a σ) * (inc tail)ᵀ) y x := by
    simp only [activated, edges, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.transpose_apply, inc_entry, target, reduceCtorEq, if_false, mul_zero,
      sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single a]
    · simp [eq_comm (a := Sum.inr x), hv, pick, eq_comm (a := tail i)]
    · intro b _ h
      simp [eq_comm (a := Sum.inr x), hv, h]
    · simp
  refine ⟨Matrix.ext h₁, ?_, ?_⟩
  · have ht : (activated v g σ)ᵀ = activated v g σ := by
      simp only [activated, edges, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, add_comm]
    ext x y
    change activated v g σ (.inr x) (.inl y) = _
    rw [← Matrix.transpose_apply (M := activated v g σ), ht, h₁]
    rw [← Matrix.transpose_apply (M := inc tail * (inc (g ∘ pick a σ))ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  · ext x y
    change activated v g σ (.inr x) (.inr y) = 0
    simp [activated, edges, Matrix.mul_apply, target]

omit [DecidableEq ι] in
/-- Restriction of the switched inverse. No injectivity of individual
tail slots is required. -/
theorem supported_green {A B : Matrix Ω Ω ℂ} {z : ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hz : 0 < z.im) {f : ν → Ω} (hf : Function.Injective f)
    {v w l : ι → ν}
    (he : B = A - (edges (f ∘ v) (f ∘ w) - edges (f ∘ v) (f ∘ l))) :
    ((green B z).submatrix f f)⁻¹ =
      ((green A z).submatrix f f)⁻¹ - edges v w + edges v l := by
  rw [compose_edges, compose_edges, ← Matrix.sub_mul, ← Matrix.mul_sub] at he
  have h := (green_update hA hB hz hf he).2.2.1
  rw [h]
  abel

end Incidence

section Ideal
/-- The rematched ideal coupling is a partial matching. Each selected
terminal f i is isolated and has diagonal q i inverted. -/
structure IdealPins (M : Matrix ν ν ℂ) (f : ι → ν) (q : ι → ℂ) (B : ℝ) where
  d : ν → ℂ
  w : ν → ℂ
  e : Equiv.Perm ν
  nonneg : 0 ≤ B
  matrix : ∀ i j, M i j = (if i=j then d i else 0) + (if e i=j then w i else 0)
  invol : Function.Involutive e
  equal : ∀ i, w i = w (e i)
  det : ∀ i, d i * d (e i) - w i^2 ≠ 0
  first : ∀ i, ‖d (e i)/(d i * d (e i) - w i^2)‖ ≤ B
  second : ∀ i, ‖w i/(d i * d (e i) - w i^2)‖ ≤ B
  isolated : ∀ i, w (f i) = 0
  pins : ∀ i, d (f i) * q i = 1

variable {M : Matrix ν ν ℂ} {f : ι → ν} {q : ι → ℂ} {B : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem IdealPins.bound (p : IdealPins M f q B) :
    IsUnit M ∧ ‖M⁻¹‖ ≤ 2*B :=
  ideal_bound p.nonneg p.matrix p.invol p.equal p.det p.first p.second

theorem IdealPins.project (p : IdealPins M f q B) :
    (inc f)ᵀ * M⁻¹ = diagonal q * (inc f)ᵀ ∧ M⁻¹ * inc f = inc f * diagonal q := by
  have ht : Mᵀ = M := by
    ext i j
    rw [Matrix.transpose_apply, p.matrix, p.matrix]
    have he : p.e j = i ↔ p.e i = j := by
      constructor <;> intro h <;> rw [← h, p.invol]
    by_cases hi : i = j
    · subst i
      rfl
    simp only [if_neg hi, if_neg (Ne.symm hi), he, zero_add]
    split_ifs with h
    · rw [← h, ← p.equal]
    · rfl
  have hm : M * (inc f * diagonal q) = inc f := by
    rw [← Matrix.mul_assoc, mul_inc]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, p.matrix, inc_entry]
    have hz : (if p.e i = f j then p.w i else 0) = 0 := by
      split_ifs with h
      · rw [p.equal, h, p.isolated]
      · rfl
    rw [hz, add_zero]
    split_ifs with h
    · rw [h, p.pins]
    · rw [zero_mul]
  have hi : M⁻¹ * inc f = inc f * diagonal q := by
    conv_lhs => rw [← hm]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp p.bound.1),
      Matrix.one_mul]
  refine ⟨?_, hi⟩
  have h := congrArg Matrix.transpose hi
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
       Matrix.transpose_nonsing_inv, ht] at h

end Ideal

section Frame

/-- Frame for a single set of selected sites. K is the old restricted
Green matrix. D is the old approximation before inversion. There is only
one structured error and one interaction across all permutations. -/
structure Frame (a : α) (v : ι × α → ν ⊕ κ) (g : ι × α → ν) (tail : ι → κ)
    (K : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ) (q : ι → ℂ) (H : Matrix ι ι ℂ)
    (h : ι → α → ℂ) (d : ν → ℂ) (B ε φ : ℝ) where
  D : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ
  C : ℝ
  tails : ∀ i b x, v (i,b) = Sum.inr x ↔ b = a ∧ tail i = x
  pins : Function.Injective g
  cross : (K⁻¹ - activated v g 1).toBlocks₁₂ = 0
  cross' : (K⁻¹ - activated v g 1).toBlocks₂₁ = 0
  unit : IsUnit D
  op : ‖D⁻¹‖ ≤ C
  small : C * ‖K - D‖ ≤ 1/2
  interaction : 2*C^2*‖K - D‖ ≤ φ
  oldUnit : IsUnit (terminals a H h)
  refUnit : IsUnit (diagonal (fun w : ι × α => q w.1))
  refBound : ‖diagonal (fun w : ι × α => q w.1)‖ ≤ 2*B
  oldBlock : ((D⁻¹ - activated v g 1).toBlocks₁₁ - diagonal d).submatrix g g =
    (terminals a H h)⁻¹ - (diagonal (fun w : ι × α => q w.1))⁻¹
  err : ‖(D⁻¹ - activated v g 1).toBlocks₁₁ - diagonal d‖ ≤ ε
  smallExt : 2*B*(ε+φ) ≤ 1/2
  matching : ∀ σ, IdealPins (diagonal d + (activated v g σ).toBlocks₁₁)
    (g ∘ pick a σ) q B

variable {a : α} {v : ι × α → ν ⊕ κ} {g : ι × α → ν} {tail : ι → κ}
  {K : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ} {q : ι → ℂ} {H : Matrix ι ι ℂ}
  {h : ι → α → ℂ} {d : ν → ℂ} {B ε φ : ℝ}

def reference (K : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ) (tail : ι → κ) (q : ι → ℂ) :=
  (K⁻¹).toBlocks₂₂ - inc tail * diagonal q * (inc tail)ᵀ

def Frame.exterior (p : Frame a v g tail K q H h d B ε φ)
    (σ : ι → Equiv.Perm α) : Exterior ν a H h q σ (2*B) ε φ where
  M := diagonal d + (activated v g σ).toBlocks₁₁
  E := (p.D⁻¹ - activated v g 1).toBlocks₁₁ - diagonal d
  Φ := (K⁻¹ - p.D⁻¹).toBlocks₁₁
  g := g
  inj := p.pins
  unit := (p.matching σ).bound.1
  bounded := (p.matching σ).bound.2
  old := p.oldUnit
  refUnit := p.refUnit
  refBound := p.refBound
  oldError := p.oldBlock
  rows := (p.matching σ).project.1
  cols := (p.matching σ).project.2
  err := p.err
  interaction := by
    have he := (inverse_estimate p.unit p.op p.small).2.2.1
    rw [add_sub_cancel] at he
    exact (compression Sum.inl_injective _).trans (he.trans p.interaction)
  small := p.smallExt

/-- B.split. The entire switched compression is recovered, including the
two off-diagonal blocks connecting repeated tails to the new pins. -/
theorem Frame.update (p : Frame a v g tail K q H h d B ε φ) (σ : ι → Equiv.Perm α) :
    (p.exterior σ).full (reference K tail q) (inc tail) =
      K⁻¹ - activated v g 1 + activated v g σ := by
  have he := cross_block (g := g) p.tails σ
  have ho := cross_block (g := g) p.tails 1
  let X := activated v g 1
  let Y := activated v g σ
  have h11 :
      (diagonal d + Y.toBlocks₁₁) +
        (((p.D⁻¹-X).toBlocks₁₁ - diagonal d) + (K⁻¹-p.D⁻¹).toBlocks₁₁) =
      (K⁻¹-X+Y).toBlocks₁₁ := by
    change diagonal d + Y.toBlocks₁₁ +
       ((p.D⁻¹).toBlocks₁₁ - X.toBlocks₁₁ - diagonal d +
         ((K⁻¹).toBlocks₁₁ - (p.D⁻¹).toBlocks₁₁)) =
      (K⁻¹).toBlocks₁₁ - X.toBlocks₁₁ + Y.toBlocks₁₁
    abel
  have h12 : (K⁻¹-X+Y).toBlocks₁₂ = inc (g ∘ pick a σ) * (inc tail)ᵀ := by
    change (K⁻¹ - activated v g 1).toBlocks₁₂ + (activated v g σ).toBlocks₁₂ = _
    rw [p.cross, zero_add, he.1]
  have h21 : (K⁻¹-X+Y).toBlocks₂₁ = inc tail * (inc (g ∘ pick a σ))ᵀ := by
    change (K⁻¹ - activated v g 1).toBlocks₂₁ + (activated v g σ).toBlocks₂₁ = _
    rw [p.cross', zero_add, he.2.1]
  have h22 : (K⁻¹-X+Y).toBlocks₂₂ = reference K tail q + inc tail * diagonal q * (inc tail)ᵀ := by
    change (K⁻¹).toBlocks₂₂ - (activated v g 1).toBlocks₂₂ + (activated v g σ).toBlocks₂₂ = _
    rw [ho.2.2, he.2.2, sub_zero, add_zero, reference, sub_add_cancel]
  have hu := Matrix.fromBlocks_toBlocks (K⁻¹-X+Y)
  rw [← h11, h12, h21, h22] at hu
  exact hu

end Frame
end RandomLift.Boundary
end

noncomputable section
open Matrix RandomLift.Blocks
namespace RandomLift.Boundary

section Support
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [Fintype Ω]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq Ω]

/-- Schur elimination of unselected vertices leaves every interior
row unchanged provided all its neighbours were selected. -/
theorem intact {f : ι → Ω} (hf : Function.Injective f)
    {A : Matrix Ω Ω ℂ} (hA : IsUnit A)
    (hK : IsUnit ((A⁻¹).submatrix f f)) (i : ι)
    (hs : ∀ y, y ∉ Set.range f → A (f i) y = 0) (j : ι) :
    ((A⁻¹).submatrix f f)⁻¹ i j = A (f i) (f j) := by
  let K := (A⁻¹).submatrix f f
  let d := fun _ : Unit => i
  let R := A.submatrix (f ∘ d) f
  have he : R * (inc f)ᵀ = A.submatrix (f ∘ d) id := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases hy : y ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hy
      rw [Finset.sum_eq_single k]
      · simp [inc_entry, R]
      · intro l _ h
        simp [inc_entry, show f k ≠ f l from fun hh => h (hf hh).symm]
      · simp
    · rw [Finset.sum_eq_zero (fun l _ => by
        simp [inc_entry, show y ≠ f l from fun hh => hy ⟨l,hh.symm⟩])]
      exact (hs y hy).symm
  have h : R * K = (inc d)ᵀ := by
    have hr : R * K = (inc (f ∘ d))ᵀ * (A * A⁻¹) * inc f := by
      unfold K
      rw [← restriction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he,
        ← inc_mul A (f ∘ d), Matrix.mul_assoc (inc (f ∘ d))ᵀ]
    rw [hr, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA), Matrix.mul_one,
      compose_inc, Matrix.transpose_mul, Matrix.mul_assoc, inc_orthogonal hf, Matrix.mul_one]
  have hi := congrArg (fun X => X * K⁻¹) h
  dsimp only at hi
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (K.isUnit_iff_isUnit_det.mp hK),
    Matrix.mul_one, inc_mul] at hi
  exact congrArg (fun X : Matrix Unit ι ℂ => X () j) hi.symm

/-- A row and its transposed column have the same localization. -/
theorem intact_column {f : ι → Ω} (hf : Function.Injective f)
    {A : Matrix Ω Ω ℂ} (hA : IsUnit A) (ht : A.IsSymm)
    (hK : IsUnit ((A⁻¹).submatrix f f)) (i : ι)
    (hs : ∀ y, y ∉ Set.range f → A (f i) y = 0) (j : ι) :
    ((A⁻¹).submatrix f f)⁻¹ j i = A (f j) (f i) := by
  have ht' : (((A⁻¹).submatrix f f)⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_submatrix,
      Matrix.transpose_nonsing_inv, ht.eq]
  rw [ht'.apply, intact hf hA hK i hs j, ht.apply]

end Support
end RandomLift.Boundary
end
