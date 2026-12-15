import RandomLift.Blocks
import RandomLift.Sampling

/-!
# Effective boundary operators

The exterior and the smaller space of all terminal vertices are separate
index types. The old terminal data consist of one boundary block and scalar
donor diagonals. The same first-order term appears in two inverse expansions
after compression to the new terminals. Comparing them retains all old
off-diagonal entries whose ends were both unchanged.
-/
noncomputable section
open Matrix RandomLift.Blocks
namespace RandomLift.Boundary

section Row
attribute [local instance] Matrix.linftyOpNormedRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem row_iff (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ≤ C ↔ ∀ i, ∑ j, ‖A i j‖ ≤ C := by
  change ‖fun i => (WithLp.equiv 1 (ι → ℂ)).symm (A i)‖ ≤ C ↔ _
  rw [pi_norm_le_iff_of_nonneg hC]
  simp only [PiLp.norm_eq_of_L1]
  rfl

/-- B.inverse for the row norm. Only A needs transpose symmetry. The
maximum-entry error is free of factors depending on the dimension. -/
theorem row_inverse {A E : Matrix ι ι ℂ} {C ε : ℝ} (hA : IsUnit A) (ht : A.IsSymm)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hC : ∀ i, ∑ j, ‖A⁻¹ i j‖ ≤ C)
    (hE : ∀ i j, ‖E i j‖ ≤ ε) (hs : C * Fintype.card ι * ε ≤ 1/2) :
    IsUnit (A+E) ∧ (∀ i, ∑ j, ‖(A+E)⁻¹ i j‖ ≤ 2*C) ∧
    ∀ i j, ‖(A+E)⁻¹ i j - A⁻¹ i j‖ ≤ 2*C^2*ε := by
  have hd := A.isUnit_iff_isUnit_det.mp hA
  have hn := (row_iff A⁻¹ hc).mpr hC
  have hnE : ‖E‖ ≤ Fintype.card ι * ε := by
    apply (row_iff E (by positivity)).mpr
    intro i
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hE i j)
  rw [mul_assoc] at hs
  obtain ⟨hu,h⟩ := perturb hA (Matrix.nonsing_inv_mul _ hd) (Matrix.mul_nonsing_inv _ hd)
    hn ((mul_le_mul_of_nonneg_left hnE hc).trans hs)
  let Y := (A+E)⁻¹
  have hy : ∀ i, ∑ j, ‖Y i j‖ ≤ 2*C :=
    (row_iff Y (by positivity)).mp (h Y (Matrix.mul_nonsing_inv _
      ((A+E).isUnit_iff_isUnit_det.mp hu))).1
  refine ⟨hu, hy, ?_⟩
  intro i j
  have h₁ (l : ι) : ‖(Y * E) i l‖ ≤ 2*C*ε := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, ‖Y i k * E k l‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖Y i k‖ * ε := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hE _ _) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact hy i
  have hi : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht.eq]
  have hi' (l : ι) : A⁻¹ l j = A⁻¹ j l :=
    congrArg (fun X : Matrix ι ι ℂ => X j l) hi
  have hds := Matrix.inv_sub_inv (iff_of_true hu hA)
  rw [show A - (A + E) = -E by rw [← sub_sub, sub_self, zero_sub],
    Matrix.mul_neg, Matrix.neg_mul] at hds
  rw [← Matrix.sub_apply, hds, Matrix.neg_apply, norm_neg]
  change ‖(Y * E * A⁻¹) i j‖ ≤ _
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ l, ‖(Y * E) i l * A⁻¹ l j‖ := norm_sum_le _ _
    _ ≤ ∑ l, 2*C*ε * ‖A⁻¹ j l‖ := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul, hi' l]
      exact mul_le_mul_of_nonneg_right (h₁ l) (norm_nonneg _)
    _ ≤ 2*C*ε*C := by rw [← Finset.mul_sum]; gcongr; exact hC j
    _ = _ := by ring

end Row


open scoped Matrix.L2OpNorm
variable {ι α ν : Type*} [Fintype ι] [Fintype α] [Fintype ν]
variable [DecidableEq ι] [DecidableEq α] [DecidableEq ν]

section Effective
/-- The original terminal in group i occupies position a. -/
def pick (a : α) (σ : ι → Equiv.Perm α) (i : ι) : ι × α := (i, σ i a)

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
theorem pick_injective (a : α) (σ : ι → Equiv.Perm α) : Function.Injective (pick a σ) :=
  fun _ _ h => congrArg Prod.fst h

/-- Old terminal block, with the diagonal of H incorporated into h at a. -/
def terminals (a : α) (H : Matrix ι ι ℂ) (h : ι → α → ℂ) :
    Matrix (ι × α) (ι × α) ℂ :=
  Matrix.of fun u v => if u = v then h u.1 u.2
    else if u.2 = a ∧ v.2 = a then H u.1 v.1 else 0

def fixedOff (a : α) (H : Matrix ι ι ℂ) (σ : ι → Equiv.Perm α) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = j then 0
    else if σ i a = a ∧ σ j a = a then H i j else 0

def firstOrder (a : α) (H : Matrix ι ι ℂ) (h : ι → α → ℂ) (q : ι → ℂ)
    (σ : ι → Equiv.Perm α) : Matrix ι ι ℂ :=
  diagonal (fun i => h i (σ i a) - q i) + fixedOff a H σ

omit [Fintype ι] [Fintype α] in
theorem retained (a : α) (H : Matrix ι ι ℂ) (h : ι → α → ℂ) (q : ι → ℂ)
    (σ : ι → Equiv.Perm α) :
    (terminals a H h).submatrix (pick a σ) (pick a σ) =
      diagonal q + firstOrder a H h q σ := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [terminals, pick, firstOrder, fixedOff]
  · simp [terminals, pick, firstOrder, fixedOff, Matrix.diagonal_apply, he]

/-- Exact compression of the linear term on a component of X. -/
theorem first_compression {X E : Matrix ν ν ℂ} {D : Matrix ι ι ℂ}
    {f : ι → ν} (hf : Function.Injective f)
    (hl : (inc f)ᵀ * X = D * (inc f)ᵀ) (hr : X * inc f = inc f * D) :
    (X - X*E*X).submatrix f f = D - D * E.submatrix f f * D := by
  have h : X.submatrix f f = D := by
    rw [← restriction, hl, Matrix.mul_assoc, inc_orthogonal hf, Matrix.mul_one]
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, h, ← restriction, ← restriction]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc _ X, hr]
  simp only [Matrix.mul_assoc]

/-- Compressing the reference diagonal can be done with any selected pin. -/
theorem ref_compression (E : Matrix (ι × α) (ι × α) ℂ) (q : ι → ℂ)
    (a : α) (σ : ι → Equiv.Perm α) :
    let Q := diagonal (fun w : ι × α => q w.1)
    let t := pick a σ
    (Q - Q*E*Q).submatrix t t = diagonal q - diagonal q * E.submatrix t t * diagonal q := by
  ext i j
  dsimp only
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.submatrix_apply]
  simp [Matrix.diagonal_apply, (pick_injective a σ).eq_iff]
  rfl

/-- Effective boundary approximation by comparing first-order expansions
before and after the change of matching. The larger terminal space has all
old donor endpoints. Its size does not enter either norm estimate. -/
theorem effective_general {M E Φ : Matrix ν ν ℂ} {C ε φ : ℝ}
    {g : ι × α → ν} (hg : Function.Injective g) (a : α) (σ : ι → Equiv.Perm α)
    {R : Matrix (ι × α) (ι × α) ℂ} {q : ι → ℂ}
    (hM : IsUnit M) (hC : ‖M⁻¹‖ ≤ C)
    (hR : IsUnit R)
    (hQ : IsUnit (diagonal (fun w : ι × α => q w.1)))
    (hQC : ‖diagonal (fun w : ι × α => q w.1)‖ ≤ C)
    (he : E.submatrix g g = R⁻¹ - (diagonal (fun w : ι × α => q w.1))⁻¹)
    (hl : (inc (g ∘ pick a σ))ᵀ * M⁻¹ = diagonal q * (inc (g ∘ pick a σ))ᵀ)
    (hr : M⁻¹ * inc (g ∘ pick a σ) = inc (g ∘ pick a σ) * diagonal q)
    (hE : ‖E‖ ≤ ε) (hΦ : ‖Φ‖ ≤ φ) (hs : C*(ε+φ) ≤ 1/2) :
    let t := pick a σ
    let Y := (M + (E + Φ))⁻¹
    ‖Y.submatrix (g ∘ t) (g ∘ t) - R.submatrix t t‖ ≤
      2*C^3*(ε+φ)^2 + C^2*φ + 2*C^3*ε^2 := by
  let Q := diagonal (fun w : ι × α => q w.1)
  let t := pick a σ
  let Y := (M + (E + Φ))⁻¹
  let F := E.submatrix g g
  have ht : Function.Injective t := pick_injective _ _
  have hf := hg.comp ht
  have hc := (norm_nonneg _).trans hC
  have hφ := (norm_nonneg _).trans hΦ
  have hF : ‖F‖ ≤ ε := (compression hg E).trans hE
  have hQd := Matrix.isUnit_iff_isUnit_det _ |>.mp hQ
  have hQu : IsUnit Q⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hQ
  have hQ2 : Q⁻¹⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q hQd
  have hfq : Q⁻¹ + F = R⁻¹ := by unfold F; rw [he, add_sub_cancel]
  have hsmall : C*‖F‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hF.trans (le_add_of_nonneg_right hφ)) hc).trans hs
  have hR1 := (inverse_estimate hQu (show ‖Q⁻¹⁻¹‖ ≤ C by rw [hQ2]; exact hQC) hsmall).2.2.2
  rw [hfq, hQ2, Matrix.nonsing_inv_nonsing_inv _ (R.isUnit_iff_isUnit_det.mp hR)] at hR1
  have hR2 : ‖R - (Q - Q*F*Q)‖ ≤ 2*C^3*ε^2 := by
    rw [← sub_add]
    exact hR1.trans (by gcongr)
  have hY : ‖Y - (M⁻¹ - M⁻¹*E*M⁻¹)‖ ≤ 2*C^3*(ε+φ)^2 + C^2*φ := by
    rw [← sub_add]
    exact (quadratic_remainder hM hC hE hΦ hs).2.2
  have hm : (M⁻¹ - M⁻¹*E*M⁻¹).submatrix (g ∘ t) (g ∘ t) = (Q - Q*F*Q).submatrix t t := by
    rw [first_compression hf hl hr, ref_compression]
    rfl
  have hy := (compression hf _).trans hY
  have hrt := (compression ht _).trans hR2
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, hm] at hy
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, norm_sub_rev] at hrt
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hy hrt)
end Effective

/-- The structural data of B.split. The two equations for the isolated
columns and rows express the reference diagonal on the selected pins.
All analytic bounds are on the old data and the interaction. -/
structure Exterior (ν : Type*) [Fintype ν] [DecidableEq ν]
    (a : α) (H : Matrix ι ι ℂ) (h : ι → α → ℂ) (q : ι → ℂ)
    (σ : ι → Equiv.Perm α) (C ε φ : ℝ) where
  M : Matrix ν ν ℂ
  E : Matrix ν ν ℂ
  Φ : Matrix ν ν ℂ
  g : ι × α → ν
  inj : Function.Injective g
  unit : IsUnit M
  bounded : ‖M⁻¹‖ ≤ C
  old : IsUnit (terminals a H h)
  refUnit : IsUnit (diagonal (fun w : ι × α => q w.1))
  refBound : ‖diagonal (fun w : ι × α => q w.1)‖ ≤ C
  oldError : E.submatrix g g = (terminals a H h)⁻¹ -
    (diagonal (fun w : ι × α => q w.1))⁻¹
  rows : (inc (g ∘ pick a σ))ᵀ * M⁻¹ = diagonal q * (inc (g ∘ pick a σ))ᵀ
  cols : M⁻¹ * inc (g ∘ pick a σ) = inc (g ∘ pick a σ) * diagonal q
  err : ‖E‖ ≤ ε
  interaction : ‖Φ‖ ≤ φ
  small : C*(ε+φ) ≤ 1/2

def effectiveError (C ε φ : ℝ) := 2*C^3*(ε+φ)^2 + C^2*φ + 2*C^3*ε^2
def size (C ε φ : ℝ) := 2*C^2*(ε+φ)

variable {a : α} {H : Matrix ι ι ℂ} {h : ι → α → ℂ} {q : ι → ℂ}
  {σ : ι → Equiv.Perm α} {C ε φ : ℝ}

def Exterior.delta (e : Exterior ν a H h q σ C ε φ) :=
  let f := e.g ∘ pick a σ
  ((e.M + (e.E + e.Φ))⁻¹).submatrix f f - diagonal q

/-- B.effective. The leading term and both quantitative operator bounds. -/
theorem Exterior.effective (e : Exterior ν a H h q σ C ε φ) :
    ‖e.delta - firstOrder a H h q σ‖ ≤ effectiveError C ε φ ∧
    ‖e.delta‖ ≤ size C ε φ := by
  constructor
  · have h₁ := effective_general e.inj a σ e.unit e.bounded e.old e.refUnit e.refBound
      e.oldError e.rows e.cols e.err e.interaction e.small
    dsimp only at h₁
    rw [retained a H h q σ, ← sub_sub] at h₁
    exact h₁
  · have hc := (norm_nonneg _).trans e.bounded
    have hb := (norm_add_le _ _).trans (add_le_add e.err e.interaction)
    have hd := (inverse_estimate e.unit e.bounded
      ((mul_le_mul_of_nonneg_left hb hc).trans e.small)).2.2.1
    have hf := e.inj.comp (pick_injective a σ)
    have hq : (e.M⁻¹).submatrix (e.g ∘ pick a σ) (e.g ∘ pick a σ) = diagonal q := by
      rw [← restriction, e.rows, Matrix.mul_assoc, inc_orthogonal hf, Matrix.mul_one]
    have hm := (compression hf _).trans hd
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, hq] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hb (by positivity))

section Expansion
open Sampling
def coeff (l : Matrix Unit ι ℂ) (p : Matrix ι Unit ℂ) (i : ι) := l () i * p i ()

def diagTerm (a : α) (h : ι → α → ℂ) (q c : ι → ℂ) (σ : ι → Equiv.Perm α) :=
  ∑ i, c i * (h i (σ i a) - q i)

def offTerm (a : α) (H : Matrix ι ι ℂ) (l : Matrix Unit ι ℂ) (p : Matrix ι Unit ℂ)
    (σ : ι → Equiv.Perm α) :=
  ∑ i ∈ stationary a σ, ∑ j ∈ stationary a σ,
    if i = j then 0 else l () i * H i j * p j ()

omit [Fintype α] in
theorem separated_terms (a : α) (H : Matrix ι ι ℂ) (h : ι → α → ℂ) (q : ι → ℂ)
    (σ : ι → Equiv.Perm α) (l : Matrix Unit ι ℂ) (p : Matrix ι Unit ℂ) :
    (l * firstOrder a H h q σ * p) () () =
      diagTerm a h q (coeff l p) σ + offTerm a H l p σ := by
  rw [firstOrder, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  congr 1
  · rw [Matrix.mul_apply, diagTerm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, coeff]
    ring
  · rw [Matrix.mul_assoc, Matrix.mul_apply, offTerm, stationary, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    by_cases hi : σ i a = a
    · rw [if_pos hi]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j a = a <;> by_cases hij : i = j <;>
        simp [fixedOff, hi, hj, hij, mul_assoc]
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      simp [fixedOff, hi]

omit [Fintype α] in
/-- G.offdiag. Count only the retained pairs. -/
theorem off_bound {l : Matrix Unit ι ℂ} {p : Matrix ι Unit ℂ} {b r : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hl : ∀ i, ‖l () i‖ ≤ b) (hp : ∀ i, ‖p i ()‖ ≤ b)
    (hH : ∀ i j, i ≠ j → ‖H i j‖ ≤ r)
    {n : ℕ} (hs : (stationary a σ).card ≤ n) :
    ‖offTerm a H l p σ‖ ≤ (n : ℝ)^2*b^2*r := by
  let F := stationary a σ
  have h₁ (i j : ι) : ‖if i = j then (0 : ℂ) else l () i * H i j * p j ()‖ ≤ b*r*b := by
    split_ifs with hi
    · rw [norm_zero]; positivity
    rw [norm_mul, norm_mul]
    have := hH i j hi
    gcongr
    · exact hl i
    · exact hp j
  calc
    _ ≤ ∑ _i ∈ F, ∑ _j ∈ F, b*r*b := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h₁ i j))
    _ = (F.card : ℝ)^2*b^2*r := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

def leadingError (C ε φ u v w : ℝ) :=
  v * (2*u*(size C ε φ)^2 + effectiveError C ε φ) * w

/-- B.leading. Here p and l are columns and rows on the old slots. The
only hypothesis on the new column is the exact equation B.identity. -/
theorem expansion (e : Exterior ν a H h q σ C ε φ)
    {U : Matrix ι ι ℂ} {l : Matrix Unit ι ℂ} {p y : Matrix ι Unit ℂ}
    {value ref : ℂ}
    (ht : value - ref = (l * e.delta * y) () ())
    (hy : y = p + U * e.delta * y)
    (hs : ‖U‖ * size C ε φ ≤ 1/2) :
    ‖value - ref - (diagTerm a h q (coeff l p) σ + offTerm a H l p σ)‖ ≤
      leadingError C ε φ ‖U‖ ‖l‖ ‖p‖ := by
  obtain ⟨he, hd⟩ := e.effective
  have h₁ := (leading (L := firstOrder a H h q σ) l hy
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans hs)).2.2
  have h₂ := (entry_le_op _ () ()).trans h₁
  rw [Matrix.sub_apply, separated_terms, ← ht] at h₂
  unfold leadingError
  exact h₂.trans (by gcongr)

end Expansion

section Interior
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Coordinate injection for a single interior vertex. -/
def point (x : κ) := inc (fun _ : Unit => x)

def slotRow (A : Matrix κ κ ℂ) (J : Matrix κ ι ℂ) (x : κ) :=
  (point x)ᵀ * A⁻¹ * J
def slotCol (A : Matrix κ κ ℂ) (J : Matrix κ ι ℂ) (y : κ) :=
  Jᵀ * A⁻¹ * point y

/-- The full switched operator on exterior plus interior coordinates.
The interior diagonal is written relative to the reference A. -/
def Exterior.full (e : Exterior ν a H h q σ C ε φ) (A : Matrix κ κ ℂ)
    (J : Matrix κ ι ℂ) : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ :=
  let F := inc (e.g ∘ pick a σ)
  fromBlocks (e.M + (e.E + e.Φ)) (F * Jᵀ) (J * Fᵀ) (A + J * diagonal q * Jᵀ)

theorem Exterior.interior (e : Exterior ν a H h q σ C ε φ)
    {A : Matrix κ κ ℂ} {J : Matrix κ ι ℂ} (hu : IsUnit (e.full A J)) :
    IsUnit (A - J * e.delta * Jᵀ) ∧
      ((e.full A J)⁻¹).toBlocks₂₂ = (A - J * e.delta * Jᵀ)⁻¹ := by
  let f := e.g ∘ pick a σ
  let B := e.M + (e.E + e.Φ)
  have hb : IsUnit B := (quadratic_remainder e.unit e.bounded e.err e.interaction e.small).1
  have hd : A + J * diagonal q * Jᵀ - J * (inc f)ᵀ * B⁻¹ * (inc f * Jᵀ) =
      A - J * e.delta * Jᵀ := by
    change _ = A - J * ((B⁻¹).submatrix f f - diagonal q) * Jᵀ
    rw [← restriction, Matrix.mul_sub, Matrix.sub_mul, sub_sub_eq_add_sub]
    simp only [Matrix.mul_assoc]
  have hs := schur_block hb hu
  rw [hd] at hs
  exact hs

/-- B.leading at the prescribed coordinates, starting with the full
operator and no a priori bound on its inverse. -/
theorem Exterior.entry (e : Exterior ν a H h q σ C ε φ)
    {A : Matrix κ κ ℂ} {J : Matrix κ ι ℂ} (hA : IsUnit A) (hu : IsUnit (e.full A J))
    (hs : ‖Jᵀ * A⁻¹ * J‖ * size C ε φ ≤ 1/2) (x y : κ) :
    let l := slotRow A J x
    let p := slotCol A J y
    ‖(e.full A J)⁻¹ (.inr x) (.inr y) - A⁻¹ x y -
       (diagTerm a h q (coeff l p) σ + offTerm a H l p σ)‖ ≤
      leadingError C ε φ ‖Jᵀ * A⁻¹ * J‖ ‖l‖ ‖p‖ := by
  obtain ⟨hu', he⟩ := e.interior hu
  obtain ⟨h₁,h₂⟩ := boundary_identity hA hu'
  let G := (A - J * e.delta * Jᵀ)⁻¹
  let b := Jᵀ * G * point y
  have ht : (e.full A J)⁻¹ (.inr x) (.inr y) - A⁻¹ x y =
      (slotRow A J x * e.delta * b) () () := by
    have hxy : (e.full A J)⁻¹ (.inr x) (.inr y) = G x y :=
      congrArg (fun T : Matrix κ κ ℂ => T x y) he
    rw [hxy, ← Matrix.sub_apply, h₁]
    have h := restriction (A⁻¹ * J * e.delta * (Jᵀ * G)) (fun _ : Unit => x) (fun _ : Unit => y)
    have hxy' := congrArg (fun T : Matrix Unit Unit ℂ => T () ()) h
    dsimp only [Matrix.submatrix_apply] at hxy'
    unfold slotRow b point G
    unfold G at hxy'
    simpa only [Matrix.mul_assoc] using hxy'.symm
  have hy : b = slotCol A J y + Jᵀ * A⁻¹ * J * e.delta * b := by
    have h := congrArg (fun T => T * point y) h₂
    dsimp only at h
    rw [Matrix.add_mul, Matrix.mul_assoc (Jᵀ * A⁻¹ * J * e.delta) _ (point y)] at h
    exact h
  exact expansion e ht hy hs

end Interior
end RandomLift.Boundary
end

noncomputable section
namespace RandomLift.Boundary
open Matrix Finset
open scoped Matrix.L2OpNorm

section Original
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem weighted_row (c v : ι → ℂ) :
    ‖c ⬝ᵥ v‖^2 ≤ (∑ i, ‖c i‖) * ∑ i, ‖c i‖ * ‖v i‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt ‖c i‖)
    (fun i => Real.sqrt ‖c i‖ * ‖v i‖)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (norm_nonneg _)] at h
  have hv : ‖c ⬝ᵥ v‖ ≤ ∑ i, ‖c i‖ * ‖v i‖ := by
    simpa only [dotProduct, norm_mul] using norm_sum_le univ (fun i => c i * v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans h

/-- A symmetric complex matrix of bounded absolute row sums has bounded
Euclidean operator norm with the same constant. -/
theorem row_to_op {A : Matrix ι ι ℂ} {B : ℝ}
    (hs : A.IsSymm) (hb : 0 ≤ B) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ B) : ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  change ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ x)‖ ≤ B * ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hb,
    ← Real.sqrt_mul (sq_nonneg B)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i, B * ∑ j, ‖A i j‖ * ‖x j‖^2 := by
      exact sum_le_sum fun i _ => (weighted_row (A i) x).trans
        (mul_le_mul_of_nonneg_right (hA i) (by positivity))
    _ = B * ∑ j, (∑ i, ‖A j i‖) * ‖x j‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      exact sum_congr rfl fun i _ => by rw [hs.apply]
    _ ≤ B * ∑ j, B * ‖x j‖^2 := by
      apply mul_le_mul_of_nonneg_left _ hb
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, sq]

/-- B.original with explicit constants. P is the enlarged reference,
Z is its actual Green compression. The residual is the error on the
terminal block of P⁻¹. Both changes of inverse are entrywise uniform. -/
theorem original {P Z : Matrix ι ι ℂ} {q : κ → ℂ} (f : κ → ι) {B C ε ρ : ℝ}
    (hP : IsUnit P) (hpt : P.IsSymm) (hzt : Z.IsSymm)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hp : ∀ i, ∑ j, ‖P⁻¹ i j‖ ≤ C)
    (hz : ∀ i j, ‖Z i j - P i j‖ ≤ ε)
    (hQ : IsUnit (diagonal q)) (hq : ∀ i, ‖q i‖ ≤ B)
    (hr : ∀ i j, ‖P⁻¹ (f i) (f j) - (diagonal q)⁻¹ i j‖ ≤ ρ)
    (hs : C * Fintype.card ι * ε ≤ 1/2)
    (ht : B * Fintype.card κ * (2*C^2*ε + ρ) ≤ 1/2) :
    let W := (Z⁻¹).submatrix f f
    IsUnit Z ∧ ‖Z⁻¹‖ ≤ 2*C ∧ IsUnit W ∧
    (∀ i j, ‖W i j - (diagonal q)⁻¹ i j‖ ≤ 2*C^2*ε + ρ) ∧
    (∀ i j, ‖W⁻¹ i j - diagonal q i j‖ ≤ 2*B^2*(2*C^2*ε + ρ)) := by
  have he : ∀ i j, ‖(Z - P) i j‖ ≤ ε := hz
  have h := row_inverse hP hpt hC hε hp he hs
  rw [add_sub_cancel] at h
  obtain ⟨hu, hb, hd⟩ := h
  have hzi : (Z⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hzt.eq]
  let W := (Z⁻¹).submatrix f f
  let Q := diagonal q
  have hdiff : ∀ i j, ‖(W - Q⁻¹) i j‖ ≤ 2*C^2*ε + ρ := fun i j =>
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hd (f i) (f j)) (hr i j))
  have hqt : (Q⁻¹).IsSymm := by
    unfold Matrix.IsSymm Q
    rw [Matrix.transpose_nonsing_inv, Matrix.diagonal_transpose]
  have hqi : Q⁻¹⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv _ (Q.isUnit_iff_isUnit_det.mp hQ)
  have hq' : ∀ i, ∑ j, ‖Q⁻¹⁻¹ i j‖ ≤ B := by
    rw [hqi]
    intro i
    simpa [Q, Matrix.diagonal_apply, apply_ite norm] using hq i
  have h₂ := row_inverse (Matrix.isUnit_nonsing_inv_iff.mpr hQ) hqt hB
    (by positivity) hq' hdiff ht
  rw [add_sub_cancel, hqi] at h₂
  exact ⟨hu, row_to_op hzi (by positivity) hb, h₂.1, hdiff, h₂.2.2⟩

end Original
end RandomLift.Boundary
end
