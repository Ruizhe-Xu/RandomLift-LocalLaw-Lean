import RandomLift.Full.Rematch

/-!
# Block-diagonal matrices on a collar and donor pairs

A bijection identifies the ambient coordinates with the original collar
and a family of ordered pairs. Restriction, inversion and the norm
estimate are independent of the number of donors.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.L2OpNorm
namespace RandomLift.Green

variable {X T D : Type*}

structure Split (F : T → X) (f : D × Bool → X) (M : Matrix X X ℂ) : Prop where
  bij : Function.Bijective (Sum.elim F f)
  left : ∀ i j, M (F i) (f j) = 0
  right : ∀ i j, M (f i) (F j) = 0
  different : ∀ i j, i.1 ≠ j.1 → M (f i) (f j) = 0

namespace Split
variable {F : T → X} {f : D × Bool → X} {M : Matrix X X ℂ}

theorem core_inj (h : Split F f M) : Function.Injective F :=
  fun _ _ he => Sum.inl.inj (h.bij.1 (a₁ := .inl _) (a₂ := .inl _) he)

theorem pair_inj (h : Split F f M) (i : D) :
    Function.Injective (fun b => f (i,b)) := by
  intro a b he
  exact (Prod.mk.inj (Sum.inr.inj (h.bij.1 (a₁ := .inr (i,a)) (a₂ := .inr (i,b)) he))).2

theorem core_zero (h : Split F f M) (i : T) (x : X) (hx : x ∉ Set.range F) :
    M (F i) x = 0 := by
  obtain ⟨j | j,rfl⟩ := h.bij.2 x
  · exact (hx ⟨j,rfl⟩).elim
  · exact h.left i j

theorem pair_zero (h : Split F f M) (i : D) (b : Bool) (x : X)
    (hx : x ∉ Set.range (fun c => f (i,c))) : M (f (i,b)) x = 0 := by
  obtain ⟨j | ⟨j,c⟩,rfl⟩ := h.bij.2 x
  · exact h.right _ j
  · exact h.different (i,b) (j,c) (fun he => hx ⟨c,congrArg (fun k => f (k,c)) he⟩)

section Restriction
variable [Fintype X] [DecidableEq X] [Fintype T]

theorem restrict_mul (hi : Function.Injective F)
    (hz : ∀ i x, x ∉ Set.range F → M (F i) x = 0) (v : X → ℂ) :
    (M *ᵥ v) ∘ F = M.submatrix F F *ᵥ (v ∘ F) := by
  funext i
  simp only [Function.comp_apply,mulVec,dotProduct,submatrix_apply]
  rw [← sum_image hi.injOn (f := fun j => M (F i) j * v j)]
  exact (sum_subset (subset_univ _) fun j _ hj => by
    rw [hz i j (fun h => hj (by simpa using h)),zero_mul]).symm

variable [DecidableEq T]

theorem restrict_inv (hi : Function.Injective F)
    (hz : ∀ i x, x ∉ Set.range F → M (F i) x = 0) (hu : IsUnit M) :
    (M⁻¹).submatrix F F = (M.submatrix F F)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  ext i j
  have hr := congrFun (restrict_mul hi hz (fun k => M⁻¹ k (F j))) i
  have hh := congrArg (fun L : Matrix X X ℂ => L (F i) (F j))
    (mul_nonsing_inv M ((M.isUnit_iff_isUnit_det).mp hu))
  simp only [Function.comp_apply,mulVec,dotProduct,submatrix_apply] at hr
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.one_apply, hi.eq_iff] at hh
  exact hr.symm.trans hh

theorem unit (h : Split F f M)
    (hcore : IsUnit (M.submatrix F F))
    (hpairs : ∀ i, IsUnit (M.submatrix (fun b => f (i,b)) (fun b => f (i,b)))) :
    IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hv
  funext x
  obtain ⟨i|⟨i,b⟩,rfl⟩ := h.bij.2 x
  · have hh := congrArg (fun u => u ∘ F) hv
    dsimp only at hh
    rw [restrict_mul h.core_inj h.core_zero,restrict_mul h.core_inj h.core_zero] at hh
    exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hcore hh) i
  · have hh := congrArg (fun u => u ∘ (fun c => f (i,c))) hv
    dsimp only at hh
    rw [restrict_mul (h.pair_inj i) (h.pair_zero i),
      restrict_mul (h.pair_inj i) (h.pair_zero i)] at hh
    exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr (hpairs i) hh) b

theorem inverse_core (h : Split F f M) (hu : IsUnit M) :
    (M⁻¹).submatrix F F = (M.submatrix F F)⁻¹ :=
  restrict_inv h.core_inj h.core_zero hu

omit [Fintype T] [DecidableEq T] in
theorem inverse_pair (h : Split F f M) (hu : IsUnit M) (i : D) :
    (M⁻¹).submatrix (fun b => f (i,b)) (fun b => f (i,b)) =
      (M.submatrix (fun b => f (i,b)) (fun b => f (i,b)))⁻¹ :=
  restrict_inv (h.pair_inj i) (h.pair_zero i) hu

end Restriction


variable [Fintype X] [DecidableEq X]

theorem inverse (h : Split F f M) (hu : IsUnit M) : Split F f M⁻¹ := by
  let e := Equiv.ofBijective (Sum.elim F f) h.bij
  let π : X → Option D := (Sum.elim (fun _ : T => none) (fun u : D × Bool => some u.1)) ∘ e.symm
  have hF (i : T) : π (F i) = none := by
    change π (e (.inl i)) = _
    simp [π]
  have hf (i : D × Bool) : π (f i) = some i.1 := by
    change π (e (.inr i)) = _
    simp [π]
  have hb : ∀ i j, π i ≠ π j → M i j = 0 := by
    intro x y hxy
    obtain ⟨i|i,rfl⟩ := h.bij.2 x <;> obtain ⟨j|j,rfl⟩ := h.bij.2 y
    · exact (hxy ((hF i).trans (hF j).symm)).elim
    · exact h.left i j
    · exact h.right i j
    · exact h.different i j fun he => hxy ((hf i).trans ((congrArg some he).trans (hf j).symm))
  have hi := Blocks.inverse_blocks hu hb
  exact ⟨h.bij, fun i j => hi _ _ (by simp [hF,hf]),
    fun i j => hi _ _ (by simp [hF,hf]),fun i j hne => hi _ _ (by simp [hf,hne])⟩

private theorem pair_norm {A : Matrix Bool Bool ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ i j, ‖A i j‖ ≤ t) : ‖A‖ ≤ 2*t := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (Residual.op_sq_le_hs A).trans ?_
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hp i j) 2) ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat]
  exact le_of_eq (by ring)

variable [Fintype T] [DecidableEq T]

private theorem square_action (hi : Function.Injective F)
    (hz : ∀ i x, x ∉ Set.range F → M (F i) x = 0) {B : ℝ}
    (hm : ‖M.submatrix F F‖ ≤ B) (v : X → ℂ) :
    ∑ i, ‖(M *ᵥ v) (F i)‖^2 ≤ B^2 * ∑ i, ‖v (F i)‖^2 := by
  let u := (EuclideanSpace.equiv T ℂ).symm (v ∘ F)
  let w := (EuclideanSpace.equiv T ℂ).symm (M.submatrix F F *ᵥ (v ∘ F))
  have he : ‖w‖ ≤ B * ‖u‖ :=
    ((M.submatrix F F).l2_opNorm_mulVec u).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [EuclideanSpace.norm_eq,mul_pow,EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at hs
  dsimp only [w] at hs
  rw [← restrict_mul hi hz] at hs
  exact hs

variable [Fintype D]

omit [DecidableEq X] [DecidableEq T] in
private theorem partition_sum (h : Split F f M) (g : X → ℝ) :
    ∑ x, g x = (∑ i, g (F i)) + ∑ d, ∑ b, g (f (d,b)) := by
  rw [← (Equiv.ofBijective _ h.bij).sum_comp g, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Uniform bound for the complete inverse from bounds on the old
collar block and on the four entries of each donor block. -/
theorem op (h : Split F f M) {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hm : ‖M.submatrix F F‖ ≤ B) (hp : ∀ i b c, ‖M (f (i,b)) (f (i,c))‖ ≤ t) :
    ‖M‖ ≤ B + 2*t := by
  have hb : 0 ≤ B + 2*t := by positivity
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  change ‖(EuclideanSpace.equiv X ℂ).symm (M *ᵥ x)‖ ≤ (B + 2*t) * ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hb,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [h.partition_sum, h.partition_sum (fun i => ‖x i‖^2), mul_add, Finset.mul_sum _ (fun i =>
    ∑ b, ‖x (f (i,b))‖^2)]
  refine add_le_add (square_action h.core_inj h.core_zero (hm.trans (by linarith)) x) ?_
  apply sum_le_sum
  intro i _
  exact square_action (h.pair_inj i) (h.pair_zero i)
    ((pair_norm ht (hp i)).trans (by linarith)) x

end Split
end RandomLift.Green
end

