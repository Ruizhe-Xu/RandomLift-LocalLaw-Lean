import RandomLift.Blocks
import RandomLift.Residual

/-!
# Single-fibre rematching on the actual adjacency matrix

Both ends of each selected original edge are stored in the original order.
The incidence matrix of these ends embeds the difference of two permutation
matchings. The same slot order is used in all compressed Green matrices.
-/
noncomputable section
open Matrix RandomLift.Blocks
open scoped Matrix.L2OpNorm

namespace RandomLift.Residual

section Support
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem supported_rows {A : Matrix ι ι ℂ} {f : κ → ι} (hf : Function.Injective f)
    (hs : ∀ x y, x ∉ Set.range f → A x y = 0) : inc f * (inc f)ᵀ * A = A := by
  rw [Matrix.mul_assoc, inc_mul]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hi
    rw [Finset.sum_eq_single k]
    · simp [inc_entry]
    · intro l _ h
      simp [inc_entry, show f k ≠ f l from fun he => h (hf he).symm]
    · simp
  · rw [hs i j hi]
    apply Finset.sum_eq_zero
    intro k _
    simp [inc_entry, show i ≠ f k from fun he => hi ⟨k, he.symm⟩]

omit [DecidableEq κ] in
theorem supported_matrix {A : Matrix ι ι ℂ} {f : κ → ι} (hf : Function.Injective f)
    (ha : A.IsSymm) (hs : ∀ x y, x ∉ Set.range f → A x y = 0) :
    inc f * (A.submatrix f f) * (inc f)ᵀ = A := by
  have hl := supported_rows hf hs
  have hr := congrArg Matrix.transpose hl
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ha.eq] at hr
  rw [← restriction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr]
end Support

section Adjacency
variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) {i j : V} (h : H.Adj i j) {s : Finset (Fin N)}

include h in
theorem slot_injective : Function.Injective (slot ω i j s) := by
  rintro (x|x) (y|y) he <;>
    simp only [slot, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
      Equiv.apply_eq_iff_eq, Subtype.val_inj] at he
  · rw [he.2]
  · exact (h.ne he.1).elim
  · exact (h.ne.symm he.1).elim
  · rw [he.2]

/-- The new edges on the old endpoint coordinates are exactly the
permutation matching. There are no edges internal to either fibre. -/
theorem slot_adjacency (σ : Equiv.Perm ↥s) :
    (adjacency (rematch ω h σ)).submatrix (slot ω i j s) (slot ω i j s) =
      pairs 0 0 σ := by
  have hb (x y : ↥s) :
      adjacency (rematch ω h σ) (i,x) (j,edgePerm ω i j y) =
        if σ x = y then 1 else 0 := by
    simp [adjacency, liftGraph_adj, h, rematch_apply, Subtype.val_inj]
  ext (x|x) (y|y)
  · simp [slot, adjacency, liftGraph_adj, pairs, Matrix.diagonal_apply]
  · exact hb x y
  · rw [Matrix.submatrix_apply, (adjacency_symm _).apply]
    exact hb y x
  · simp [slot, adjacency, liftGraph_adj, pairs, Matrix.diagonal_apply]

/-- Any changed row is indexed by an old endpoint. -/
theorem rematch_support (σ : Equiv.Perm ↥s) :
    ∀ x y, x ∉ Set.range (slot ω i j s) →
      (adjacency ω - adjacency (rematch ω h σ)) x y = 0 := by
  rintro ⟨k,a⟩ ⟨l,b⟩ hx
  rw [Matrix.sub_apply, sub_eq_zero]
  by_cases hkl : (k,l) = (i,j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkl
    have ha : a ∉ s := fun he => hx ⟨.inl ⟨a,he⟩, rfl⟩
    simp [adjacency, liftGraph_adj, rematch_outside ω h σ ha]
  by_cases hlk : (k,l) = (j,i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlk
    rw [(adjacency_symm _).apply, (adjacency_symm (rematch _ _ _)).apply]
    by_cases hb : b ∈ s
    · let t : ↥s := ⟨b,hb⟩
      have ha : edgePerm ω l k b ≠ a :=
        fun he => hx ⟨.inr t, Prod.ext rfl he⟩
      have hc : edgePerm (rematch ω h σ) l k b ≠ a := by
        change edgePerm (rematch ω h σ) l k t ≠ a
        rw [rematch_apply]
        exact fun he => hx ⟨.inr (σ t), Prod.ext rfl he⟩
      simp [adjacency, liftGraph_adj, ha, hc]
    · simp [adjacency, liftGraph_adj, rematch_outside ω h σ hb]
  · simp [adjacency, liftGraph_adj, rematch_other ω h σ hkl hlk]

/-- S.xi for a single fibre. -/
theorem adjacency_rematch [Fintype V] (σ : Equiv.Perm ↥s) :
    let J := inc (slot ω i j s)
    adjacency (rematch ω h σ) = adjacency ω - J * (pairs 0 0 1 - pairs 0 0 σ) * Jᵀ := by
  have ht : (adjacency ω - adjacency (rematch ω h σ)).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sub, (adjacency_symm _).eq, (adjacency_symm _).eq]
  have hm := supported_matrix (slot_injective ω h) ht (rematch_support ω h σ)
  have ho := slot_adjacency ω h (1 : Equiv.Perm ↥s)
  rw [rematch_id] at ho
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, ho, slot_adjacency] at hm
  dsimp only
  rw [hm, sub_sub_cancel]
end Adjacency

section Resolvent
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) {i j : V} (h : H.Adj i j) {s : Finset (Fin N)} {z : ℂ}

/-- R.split on the actual switched lift. The error term Φ does not depend
on σ. Matrix D is the direct sum of the original two-site Green blocks. -/
theorem green_rematch_split (hz : 0 < z.im)
    {a b δ : ↥s → ℂ} {D W : Matrix (↥s ⊕ ↥s) (↥s ⊕ ↥s) ℂ} {C : ℝ}
    (hD : IsUnit D)
    (hs : (green (adjacency ω) z).submatrix (slot ω i j s) (slot ω i j s) = D + W)
    (hi : D⁻¹ = pairs a b 1 + oldError δ)
    (hC : ‖D⁻¹‖ ≤ C) (hW : C * ‖W‖ ≤ 1/2)
    (σ : Equiv.Perm ↥s) :
    let Φ := (D+W)⁻¹ - D⁻¹
    let T := (green (adjacency (rematch ω h σ)) z).submatrix (slot ω i j s) (slot ω i j s)
    T⁻¹ = pairs a b σ + (oldError δ + Φ) ∧
    T = (pairs a b σ + (oldError δ + Φ))⁻¹ ∧ ‖Φ‖ ≤ 2*C^2*‖W‖ := by
  have he : adjacency (rematch ω h σ) - Matrix.scalar _ z =
      adjacency ω - Matrix.scalar _ z -
      inc (slot ω i j s) * (pairs 0 0 1 - pairs 0 0 σ) * (inc (slot ω i j s))ᵀ := by
    rw [adjacency_rematch, sub_right_comm]
  have hu := shift_isUnit (adjacency_hermitian (rematch ω h σ)) hz
  rw [he] at hu
  dsimp only [green]
  rw [he]
  exact rematch_split (shift_isUnit (adjacency_hermitian ω) hz) hD hs hi hC hW σ hu

/-- R.cancel, pointwise, including the fixed point cost. -/
theorem zeta_rematch_bound (hz : 0 < z.im)
    {a b δ : ↥s → ℂ} {D W : Matrix (↥s ⊕ ↥s) (↥s ⊕ ↥s) ℂ} {B C ε φ : ℝ}
    (hD : IsUnit D)
    (hs : (green (adjacency ω) z).submatrix (slot ω i j s) (slot ω i j s) = D + W)
    (hi : D⁻¹ = pairs a b 1 + oldError δ)
    (hB : ‖D⁻¹‖ ≤ B) (hW : B * ‖W‖ ≤ 1/2)
    (hδ : ∀ x, ‖δ x‖ ≤ ε) (hΦ : 2*B^2*‖W‖ ≤ φ)
    (ht : C*(ε+φ) ≤ 1/2) (σ : Equiv.Perm ↥s)
    (hM : IsUnit (pairs a b σ)) (hC : ‖(pairs a b σ)⁻¹‖ ≤ C) (x : ↥s) :
    ‖zeta (rematch ω h σ) z i j x‖ ≤
      (4*(2*C)+1)*((if σ x = x then C^2*ε else 0) + (2*C^3*(ε+φ)^2 + C^2*φ)) := by
  obtain ⟨_, hY, hφ⟩ := green_rematch_split ω h hz hD hs hi hB hW σ
  unfold zeta headDiag middle diag
  rw [rematch_apply]
  exact rematched_defect hY hM hC hδ (hφ.trans hΦ) ht x

end Resolvent
end RandomLift.Residual
end

noncomputable section
namespace RandomLift.Residual
section Samples
open Matrix
open scoped Matrix.L2OpNorm
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) (z : ℂ) (i j : V) (s : Finset (Fin N))

/-- Squared interaction of two sampled pairs. -/
def pairCross (x y : Fin N) : ℝ :=
  let g := green (adjacency ω) z
  let f := fun x => (i,x)
  let l := fun x => (j,edgePerm ω i j x)
  if x = y then 0 else
    ‖g (f x) (f y)‖^2 + ‖g (f x) (l y)‖^2 + ‖g (l x) (f y)‖^2 + ‖g (l x) (l y)‖^2

def pairD : Matrix (↥s ⊕ ↥s) (↥s ⊕ ↥s) ℂ :=
  let f := slot ω i j s
  let g := green (adjacency ω) z
  Matrix.of fun u v =>
    if Sum.elim id id u = Sum.elim id id v then g (f u) (f v) else 0

def pairW : Matrix (↥s ⊕ ↥s) (↥s ⊕ ↥s) ℂ :=
  (green (adjacency ω) z).submatrix (slot ω i j s) (slot ω i j s) - pairD ω z i j s

theorem pairDW :
    (green (adjacency ω) z).submatrix (slot ω i j s) (slot ω i j s) =
      pairD ω z i j s + pairW ω z i j s := by
  unfold pairW
  rw [add_sub_cancel]


/-- Hilbert--Schmidt domination for finite rectangular matrices. -/
theorem op_sq_le_hs {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) : ‖M‖^2 ≤ ∑ i, ∑ j, ‖M i j‖^2 := by
  let S := ∑ i, ∑ j, ‖M i j‖^2
  have hp : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖M‖ ≤ Real.sqrt S := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖(EuclideanSpace.equiv ι ℂ).symm (M *ᵥ x)‖ ≤ Real.sqrt S * ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul hp]
    apply Real.sqrt_le_sqrt
    unfold S
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => dot_norm_sq_le (M i) x)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Real.sq_sqrt hp).le

/-- R.cross. The norm of the actual interaction is bounded by the sum
of the four squared cross-entries over distinct ordered sample pairs. -/
theorem pairW_sq :
    ‖pairW ω z i j s‖^2 ≤ ∑ x ∈ s, ∑ y ∈ s, pairCross ω z i j x y := by
  refine (op_sq_le_hs _).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x = y
  · subst y
    simp [pairW, pairD, pairCross, slot]
  · have h' : (x : Fin N) ≠ y := fun he => h (Subtype.ext he)
    simp [pairW, pairD, pairCross, slot, h, h', add_assoc]
end Samples
end RandomLift.Residual
end
