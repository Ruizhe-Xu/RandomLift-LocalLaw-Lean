import RandomLift.Full.RawDraw
import RandomLift.Full.SwitchChart

/-!
# Canonical old terminal data

The augmented core block and the donor pairs are indexed separately.
Eliminating the interior before restricting to the old pins gives the
same inverse as eliminating its block in the old augmented compression.
The off-diagonal excess on old donor edges is not part of the reference.
-/
noncomputable section
open Matrix Finset RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm
namespace RandomLift.Green

section Matrices
variable {ι κ ν α : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq α]

theorem order_unit {M : Matrix ι ι ℂ} (hM : IsUnit M) (e : κ ≃ ι) :
    IsUnit (M.submatrix e e) := by
  have h : M.submatrix e e * (M⁻¹).submatrix e e = 1 := by
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM),
      Matrix.submatrix_one e e.injective]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)

/-- F.delete in exterior-first order. The old boundary is selected by g
and all interior vertices are kept in the smaller augmented block. -/
theorem old_restrict {M : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ} (g : ι → ν)
    (hM : IsUnit M) (hI : IsUnit M.toBlocks₂₂)
    (hS : IsUnit (M.submatrix (Sum.map g id) (Sum.map g id))) :
    let H := (((M⁻¹).toBlocks₁₁)⁻¹).submatrix g g
    let Z := M.submatrix (Sum.map g id) (Sum.map g id)
    IsUnit H ∧ H⁻¹ = (Z⁻¹).toBlocks₁₁ := by
  let e := Equiv.sumComm κ ν
  let r := Equiv.sumComm κ ι
  let T := M.submatrix e e
  let Z := M.submatrix (Sum.map g id) (Sum.map g id)
  have h₁ : IsUnit (fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂) := by
    rw [Matrix.fromBlocks_toBlocks]
    exact order_unit hM e
  have he : fromBlocks T.toBlocks₁₁ (T.toBlocks₁₂.submatrix id g) (T.toBlocks₂₁.submatrix g id)
      (T.toBlocks₂₂.submatrix g g) = Z.submatrix r r := by
    ext (i|i) (j|j) <;> rfl
  have h₂ := order_unit hS r
  change IsUnit (Z.submatrix r r) at h₂
  rw [← he] at h₂
  have h₃ : IsUnit T.toBlocks₁₁ := hI
  obtain ⟨h,h'⟩ := schur_compress g h₃ h₁ h₂
  rw [Matrix.fromBlocks_toBlocks, (reorder hM e).2] at h
  rw [Matrix.fromBlocks_toBlocks, (reorder hM e).2, he, (reorder hS r).2] at h'
  exact ⟨h.symm ▸ (schur_block h₃ h₂).1,h'⟩

/-- Diagonal inverse entry of a two-site block, at the donor terminal. -/
theorem donor_diagonal {a b c : ℂ} {T : Matrix Bool Bool ℂ}
    (hu : IsUnit T) (ha : a ≠ 0) (h₁ : T false false = a) (h₂ : T false true = b)
    (h₃ : T true false = b) (h₄ : T true true = c) :
    T⁻¹ true true * Algebra.donor a b c = 1 := by
  have he (i : Bool) := congrArg (fun X : Matrix Bool Bool ℂ => X i true)
    (Matrix.mul_nonsing_inv _ (T.isUnit_iff_isUnit_det.mp hu))
  have h := he false
  have h' := he true
  simp only [Matrix.mul_apply, Fintype.sum_bool, h₁,h₂,h₃,h₄,Matrix.one_apply,
    Bool.false_eq_true, ↓reduceIte] at h h'
  unfold Algebra.donor
  generalize T⁻¹ true true = u at h h' ⊢
  field_simp
  linear_combination a * h' - b * h

/-- Identify the inverse of the old terminal block by its values on
the distinguished positions and on the old scalar donor positions. -/
theorem terminal_inverse {H : Matrix ι ι ℂ} {h : ι → α → ℂ} {a : α}
    {E : Matrix (ι × α) (ι × α) ℂ}
    (hH : IsUnit H) (hd : ∀ i, h i a = H i i)
    (ho : ∀ i j, E (i,a) (j,a) = H⁻¹ i j)
    (hs : ∀ u v, u ≠ v → (u.2 ≠ a ∨ v.2 ≠ a) → E u v = 0)
    (hp : ∀ i k, k ≠ a → E (i,k) (i,k) * h i k = 1) :
    IsUnit (terminals a H h) ∧ (terminals a H h)⁻¹ = E := by
  have hx : E * terminals a H h = 1 := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Matrix.mul_apply]
    by_cases hk : k = a
    · subst k
      rw [Fintype.sum_prod_type]
      have h1 (m : ι) :
          (∑ t, E (i,a) (m,t) * terminals a H h (m,t) (j,l)) =
            H⁻¹ i m * terminals a H h (m,a) (j,l) := by
        rw [Finset.sum_eq_single a, ho]
        · intro t _ ht
          rw [hs _ _ (by intro he; exact ht (Prod.mk.inj he).2.symm) (Or.inr ht),zero_mul]
        · simp
      simp_rw [h1]
      by_cases hl : l = a
      · subst l
        have hr (m : ι) : terminals a H h (m,a) (j,a) = H m j := by
          by_cases hm : m = j
          · subst m; simp [terminals,hd]
          · simp [terminals,hm]
        simp_rw [hr]
        rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (H.isUnit_iff_isUnit_det.mp hH)]
        simp [Matrix.one_apply]
      · simp [terminals,Ne.symm hl,hl,Matrix.one_apply]
    · rw [Finset.sum_eq_single (i,k)]
      · by_cases hkl : (i,k) = (j,l)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkl
          simpa [terminals] using hp i k hk
        · simp only [terminals,Matrix.of_apply,if_neg hkl,if_neg (fun h : k = a ∧ l = a => hk h.1),
            mul_zero,Matrix.one_apply]
      · intro m _ hm
        rw [hs _ _ (Ne.symm hm) (Or.inl hk),zero_mul]
      · simp
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hx),
    Matrix.inv_eq_left_inv hx⟩

end Matrices

variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Local.Site V N}

namespace Sites
variable (P : Sites κ ν ω s r x y)

/-- The enlarged old core first lists the boundary ends, then the
interior. A donor is ordered as its initial and terminal endpoints. -/
def shell : Groups J ⊕ κ → ν ⊕ κ := Sum.map (P.g ∘ pick P.a 1) id

def donor : DonorIndex J P.a × Bool → ν ⊕ κ := fun i =>
  let u := (i.1.1,i.1.2.val)
  if i.2 then .inl (P.g u) else P.v u

def pin (u : Groups J × α) : ν ⊕ κ := .inl (P.g u)

def pair (i : DonorIndex J P.a) (b : Bool) := P.donor (i,b)

def shellMatrix (z : ℂ) := (P.K z).submatrix P.shell P.shell
def pairMatrix (z : ℂ) (i : DonorIndex J P.a) := (P.K z).submatrix (P.pair i) (P.pair i)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem shell_injective : Function.Injective P.shell :=
  (P.pinInj.comp (pick_injective _ _)).sumMap Function.injective_id

omit [DecidableEq α] in
theorem shell_restriction (hz : 0 < z.im) :
    IsUnit (P.oldH z) ∧ (P.oldH z)⁻¹ = ((P.shellMatrix z)⁻¹).toBlocks₁₁ := by
  have ha := adjacency_hermitian ω
  have hK : IsUnit (P.K z) := green_submatrix_isUnit ha hz P.inj
  have hI : IsUnit (P.K z).toBlocks₂₂ :=
    green_submatrix_isUnit ha hz (P.inj.comp Sum.inr_injective)
  have hZ : IsUnit (P.shellMatrix z) :=
    green_submatrix_isUnit ha hz (P.inj.comp P.shell_injective)
  exact old_restrict _ hK hI hZ

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem donor_at (i : DonorIndex J P.a) :
    P.f (P.pair i false) = origin ω s r (i.1,i.2.val) ∧
    P.f (P.pair i true) = Sampling.target ω s r (i.1,i.2.val) := by
  rw [P.origins, P.targets]
  exact ⟨rfl,rfl⟩

omit [∀ e, DecidableEq (J e)] in
theorem donor_value (hz : 0 < z.im) (i : DonorIndex J P.a)
    (hi : Function.Injective (P.pair i)) :
    (P.pairMatrix z i)⁻¹ true true * P.h z i.1 i.2.val = 1 := by
  have ha := adjacency_hermitian ω
  have hu : IsUnit (P.pairMatrix z i) :=
    green_submatrix_isUnit ha hz (P.inj.comp hi)
  have hn : P.pairMatrix z i false false ≠ 0 := by
    have hpos := green_im_pos ha hz (P.f (P.pair i false))
    intro he
    change green (adjacency ω) z (P.f (P.pair i false)) (P.f (P.pair i false)) = 0 at he
    rw [he, Complex.zero_im] at hpos
    exact hpos.false
  have ht : P.pairMatrix z i true false = P.pairMatrix z i false true :=
    (green_symm (adjacency_symm ω) z).apply _ _
  rw [Sites.h, if_neg i.2.property, ← (P.donor_at i).1, ← (P.donor_at i).2]
  exact donor_diagonal hu hn rfl rfl ht rfl

/-- The restriction of the old inverse to the complete terminal list.
Only its core block and donor diagonal entries can survive. -/
theorem identify_terminal {D : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ}
    (hz : 0 < z.im)
    (hi : ∀ i, Function.Injective (P.pair i))
    (hC : D.submatrix P.shell P.shell = (P.shellMatrix z)⁻¹)
    (hD : ∀ i, D.submatrix (P.pair i) (P.pair i) = (P.pairMatrix z i)⁻¹)
    (hS : ∀ u v, u ≠ v → (u.2 ≠ P.a ∨ v.2 ≠ P.a) → D (P.pin u) (P.pin v) = 0) :
    IsUnit (terminals P.a (P.oldH z) (P.h z)) ∧
    (terminals P.a (P.oldH z) (P.h z))⁻¹ = D.submatrix P.pin P.pin := by
  have hs := P.shell_restriction hz
  refine terminal_inverse hs.1 ?_ ?_ hS ?_
  · intro i
    simp [Sites.h]
  · intro i j
    rw [hs.2, ← hC]
    rfl
  · intro i k hk
    let t : DonorIndex J P.a := (i,⟨k,hk⟩)
    have h := P.donor_value hz t (hi t)
    rw [← hD t] at h
    exact h

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem no_old_edge (hd : ∀ i j, P.v i ≠ P.pin j) (i j : Groups J × α) :
    activated P.v P.g 1 (P.pin i) (P.pin j) = 0 := by
  have h' (x y) := Ne.symm (hd x y)
  simp [activated,edges,Matrix.mul_apply,inc_entry,h']

/-- Remove the old unit couplings and the common reference diagonal.
The remaining terminal block is exactly the old inverse deviation. -/
theorem old_block {D : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ} {d : ν → ℂ}
    (hd : ∀ i j, P.v i ≠ P.pin j)
    (hq : ∀ i, frozenQ ω z r i ≠ 0)
    (hp : ∀ i : Groups J × α, d (P.g i) = (frozenQ ω z r i.1)⁻¹)
    (hT : (terminals P.a (P.oldH z) (P.h z))⁻¹ = D.submatrix P.pin P.pin) :
    ((D - activated P.v P.g 1).toBlocks₁₁ - diagonal d).submatrix P.g P.g =
      (terminals P.a (P.oldH z) (P.h z))⁻¹ -
      (diagonal (fun w : Groups J × α => frozenQ ω z r w.1))⁻¹ := by
  have hv : (diagonal (fun w : Groups J × α => frozenQ ω z r w.1))⁻¹ =
      diagonal (fun w => (frozenQ ω z r w.1)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    rw [Matrix.diagonal_mul, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs
    · exact inv_mul_cancel₀ (hq i.1)
    · exact mul_zero _
  rw [hT, hv]
  ext i j
  change D (P.pin i) (P.pin j) - activated P.v P.g 1 (P.pin i) (P.pin j) -
      diagonal d (P.g i) (P.g j) = _
  rw [P.no_old_edge hd, sub_zero]
  simp [Matrix.diagonal_apply, P.pinInj.eq_iff, hp]
end Sites
end RandomLift.Green
end
