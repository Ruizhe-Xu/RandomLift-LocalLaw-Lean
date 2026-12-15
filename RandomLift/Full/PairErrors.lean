import RandomLift.Full.MatchRows

/-!
# Scalar criteria for all ideal matchings and the old structured error

An isolated head contributes the corresponding forward weight. At every
donor the two reference diagonal entries are the reciprocal reverse and
forward weights. Bounds for individual inverse entries therefore suffice.
-/
noncomputable section
open Matrix Finset RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm
namespace RandomLift.Green

private theorem each_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} {ρ : ℝ} (hr : 0 ≤ ρ) (h : ∀ i j, ‖X i j‖ ≤ ρ) :
    ‖X‖ ≤ Fintype.card ι * ρ := by
  refine le_of_sq_le_sq ((Residual.op_sq_le_hs X).trans ?_) (by positivity)
  calc
    _ ≤ ∑ _ : ι, ∑ _ : ι, ρ^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ]; ring

namespace Sites
variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Local.Site V N} {P : Sites κ ν ω s r x y}

def pinWeight (q q' : Groups J → ℂ) (i : Groups J) (c : Bool) :=
  if c then (q i)⁻¹ else (q' i)⁻¹

/-- Two scalar checks on each possible base pair suffice for every
slot assignment at once. -/
structure PairData (q q' : Groups J → ℂ) (B : ℝ) : Prop where
  B0 : 0 ≤ B
  nonzero : ∀ i, q i ≠ 0
  size : ∀ i, ‖q i‖ ≤ B
  pair : ∀ i c, let u := pinWeight q q' i c
                let v := pinWeight q q' i (!c)
                u * v - 1 ≠ 0 ∧ ‖v / (u*v-1)‖ ≤ B ∧ ‖1 / (u*v-1)‖ ≤ B

namespace Partition
variable (b : Partition P) (q q' : Groups J → ℂ)

def diag (b : Partition P) (q q' : Groups J → ℂ) (i : ν) :=
  Sum.elim (fun j => (q j)⁻¹)
    (fun j : DonorIndex J P.a × Bool => pinWeight q q' j.1.1 j.2)
    ((b.index 1).symm i)

omit [∀ e, DecidableEq (J e)] in
theorem original_pin (b : Partition P) (i : Groups J) :
    b.diag q q' (P.isolated 1 i) = (q i)⁻¹ := by
  have h : P.isolated 1 i = b.index 1 (.inl i) := rfl
  rw [h,diag,Equiv.symm_apply_apply]
  rfl

omit [∀ e, DecidableEq (J e)] in
theorem original_pair (b : Partition P) (i : DonorIndex J P.a) (c : Bool) :
    b.diag q q' (P.attached 1 (i,c)) = pinWeight q q' i.1 c := by
  have h : P.attached 1 (i,c) = b.index 1 (.inr (i,c)) := rfl
  rw [h,diag,Equiv.symm_apply_apply]
  rfl

omit [∀ e, DecidableEq (J e)] in
theorem terminal (b : Partition P) (j : Groups J × α) :
    b.diag q q' (P.g j) = (q j.1)⁻¹ := by
  obtain ⟨i,k⟩ := j
  by_cases hk : k = P.a
  · subst k
    exact b.original_pin q q' i
  · exact b.original_pair q q' (i,⟨k,hk⟩) true

omit [∀ e, DecidableEq (J e)] in
theorem new_pair (b : Partition P) (σ : Perms (Groups J) α) (i : DonorIndex J P.a)
    (c : Bool) :
    b.diag q q' (P.attached σ (i,c)) = pinWeight q q' i.1 c := by
  cases c
  · exact b.original_pair q q' i false
  · exact b.terminal q q' (i.1,σ i.1 i.2.val)

def ideal (b : Partition P) {q q' : Groups J → ℂ} {B : ℝ} (h : PairData q q' B)
    (σ : Perms (Groups J) α) :
    IdealPins (diagonal (b.diag q q') + (activated P.v P.g σ).toBlocks₁₁)
      (P.g ∘ pick P.a σ) q B := by
  refine IdealPins.from_match (b.index σ) (fun _ => rfl) (b.diag q q') ?_
    h.B0 h.size ?_ ?_ ?_
  · intro i
    rw [Function.comp_apply, b.terminal]
    exact inv_mul_cancel₀ (h.nonzero i)
  · intro i j
    change (Matrix.diagonal (b.diag q q') + (activated P.v P.g σ).toBlocks₁₁) (P.isolated σ i) j = _
    rw [Matrix.add_apply,pin_row σ b,add_zero,Matrix.diagonal_apply]
    rfl
  · intro i c j
    change (Matrix.diagonal (b.diag q q') + (activated P.v P.g σ).toBlocks₁₁) (P.attached σ (i,c)) j = _
    rw [Matrix.add_apply,Matrix.diagonal_apply,partner_row σ b]
    rfl
  · intro i c
    have he (t : Bool) : b.diag q q' (b.index σ (.inr (i,t))) = pinWeight q q' i.1 t :=
      b.new_pair q q' σ i t
    dsimp only
    rw [he,he]
    exact h.pair i.1 c

def deviation (b : Partition P) (z : ℂ) (d : ν → ℂ) :=
  ((b.D z)⁻¹ - activated P.v P.g 1).toBlocks₁₁ - diagonal d

omit [DecidableEq α] [∀ e, DecidableEq (J e)] in
theorem map_attached (i : DonorIndex J P.a) (c : Bool) :
    (Sum.inl (P.attached 1 (i,c)) : ν ⊕ κ) = P.pair i c := by
  cases c
  · exact (P.src_spec i).symm
  · rfl

theorem deviation_split (b : Partition P) (hz : 0 < z.im) (d : ν → ℂ) :
    Split (P.isolated 1) (P.attached 1) (b.deviation z d) := by
  have h := (b.split z).inverse (b.unit hz)
  have hb := prev_bij 1 b
  have he (i j) : b.deviation z d i j = (b.D z)⁻¹ (.inl i) (.inl j) -
      (activated P.v P.g 1).toBlocks₁₁ i j - diagonal d i j := rfl
  have hn (i j) : P.isolated 1 i ≠ P.attached 1 j :=
    fun hk => Sum.inl_ne_inr (hb.1 (a₁ := .inl i) (a₂ := .inr j) hk)
  have hi : Function.Injective (P.attached 1) :=
    fun u v h => Sum.inr.inj (hb.1 (a₁ := .inr u) (a₂ := .inr v) h)
  refine ⟨hb,?_,?_,?_⟩
  · rintro i ⟨j,c⟩
    rw [he,pin_row 1 b,map_attached,Matrix.diagonal_apply_ne _ (hn i (j,c))]
    have h0 : (b.D z)⁻¹ (.inl (P.isolated 1 i)) (P.pair j c) = 0 :=
      h.left (.inl i) (j,c)
    rw [h0,sub_zero,sub_zero]
  · rintro ⟨i,c⟩ j
    rw [he,partner_row 1 b,map_attached,Matrix.diagonal_apply_ne _ (Ne.symm (hn j (i,c)))]
    have h0 : (b.D z)⁻¹ (P.pair i c) (.inl (P.isolated 1 j)) = 0 :=
      h.right (i,c) (.inl j)
    rw [h0, if_neg (Ne.symm (hn j (i,!c))),sub_zero,sub_zero]
  · rintro ⟨i,c⟩ ⟨j,e⟩ hh
    have hne (t : Bool) : P.attached 1 (i,t) ≠ P.attached 1 (j,e) :=
      fun hk => hh (Prod.mk.inj (hi hk)).1
    rw [he,partner_row 1 b,map_attached,map_attached,
        Matrix.diagonal_apply_ne _ (hne c),if_neg (hne (!c))]
    have h0 : (b.D z)⁻¹ (P.pair i c) (P.pair j e) = 0 := h.different (i,c) (j,e) hh
    rw [h0,sub_zero,sub_zero]


theorem deviation_apply (b : Partition P) (d : ν → ℂ) (i j) :
    b.deviation z d i j = (b.D z)⁻¹ (.inl i) (.inl j) -
      (activated P.v P.g 1).toBlocks₁₁ i j - Matrix.diagonal d i j := rfl

theorem deviation_core (b : Partition P) (hz : 0 < z.im) (i j : Groups J) :
    b.deviation z (b.diag q q') (P.isolated 1 i) (P.isolated 1 j) =
      (P.oldH z)⁻¹ i j - (if i = j then (q i)⁻¹ else 0) := by
  have hcore : (b.D z)⁻¹ (.inl (P.isolated 1 i)) (.inl (P.isolated 1 j)) =
      (P.oldH z)⁻¹ i j := by
    rw [(P.shell_restriction hz).2, ← b.core_inverse hz]
    rfl
  have hinj : Function.Injective (P.isolated 1) :=
    fun u v h => Sum.inl.inj ((prev_bij 1 b).1 (a₁ := .inl u) (a₂ := .inl v) h)
  rw [b.deviation_apply, hcore, pin_row 1 b, sub_zero, Matrix.diagonal_apply,
    b.original_pin q q' i]
  simp only [hinj.eq_iff]

theorem deviation_pair (b : Partition P) (hz : 0 < z.im)
    (i : DonorIndex J P.a) (c t : Bool) :
    b.deviation z (b.diag q q') (P.attached 1 (i,c)) (P.attached 1 (i,t)) =
      (P.pairMatrix z i)⁻¹ c t - (if c=t then pinWeight q q' i.1 c else 1) := by
  have hinj : Function.Injective (P.attached 1) :=
    fun u v h => Sum.inr.inj ((prev_bij 1 b).1 (a₁ := .inr u) (a₂ := .inr v) h)
  rw [b.deviation_apply,map_attached,map_attached,← b.block_inverse hz i,
    Matrix.submatrix_apply,partner_row 1 b,Matrix.diagonal_apply,
    b.original_pair q q' i c]
  cases c <;> cases t <;> simp [hinj.eq_iff]

theorem error_bound (b : Partition P) (hz : 0 < z.im) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (he : 0 ≤ δ)
    (hc : ∀ i j, ‖(P.oldH z)⁻¹ i j - (if i=j then (q i)⁻¹ else 0)‖ ≤ ρ)
    (hp : ∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v -
      (if u=v then pinWeight q q' i.1 u else 1)‖ ≤ δ) :
    ‖b.deviation z (b.diag q q')‖ ≤ Fintype.card (Groups J)*ρ + 2*δ := by
  apply (b.deviation_split hz _).op (by positivity) he
  · apply each_entry hρ
    intro i j
    rw [Matrix.submatrix_apply,b.deviation_core q q' hz]
    exact hc i j
  · intro i u v
    rw [b.deviation_pair q q' hz]
    exact hp i u v
end Partition


/-- The pointwise conditions to check before applying the perturbation
argument. No quantification over rematchings occurs here. -/
structure ScalarChecks (P : Sites κ ν ω s r x y) (z : ℂ)
    (q' : Groups J → ℂ) (B ρ δ φ C t : ℝ) : Prop where
  coreNonneg : 0 ≤ C
  pairNonneg : 0 ≤ t
  hρ : 0 ≤ ρ
  hδ : 0 ≤ δ
  core : ‖(P.shellMatrix z)⁻¹‖ ≤ C
  pair : ∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v‖ ≤ t
  ideal : PairData (frozenQ ω z r) q' B
  coreError : ∀ i j,
    ‖(P.oldH z)⁻¹ i j - (if i=j then (frozenQ ω z r i)⁻¹ else 0)‖ ≤ ρ
  pairError : ∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v -
    (if u=v then pinWeight (frozenQ ω z r) q' i.1 u else 1)‖ ≤ δ
  small : (C+2*t)*φ ≤ 1/2
  smallExt : 2*B*((Fintype.card (Groups J)*ρ + 2*δ) + 2*(C+2*t)^2*φ) ≤ 1/2

variable {q' : Groups J → ℂ} {B ρ δ φ C t : ℝ}

def ScalarChecks.estimates (h : ScalarChecks P z q' B ρ δ φ C t)
    (b : P.Partition) (hz : 0 < z.im) :
    Estimates b z B (Fintype.card (Groups J)*ρ + 2*δ) φ C t
      (b.diag (frozenQ ω z r) q') where
  coreNonneg := h.coreNonneg
  pairNonneg := h.pairNonneg
  core := h.core
  pair := h.pair
  q := h.ideal.nonzero
  size := fun i => (h.ideal.size i).trans (by linarith [h.ideal.B0])
  reference := b.terminal _ _
  B0 := h.ideal.B0
  oldError := b.error_bound _ _ hz h.hρ h.hδ h.coreError h.pairError
  ideal := b.ideal h.ideal
  small := h.small
  smallExt := h.smallExt

def ScalarChecks.separation (h : ScalarChecks P z q' B ρ δ φ C t)
    (b : P.Partition) (hz : 0 < z.im)
    {F : Finset (V × Fin N)} (e : ↥F ≃ Groups J ⊕ κ)
    (he : ∀ i, P.f (P.shell (e i)) = i.val) (hp : 0 < φ)
    (hu : energy ω z F r P.a φ (raw P.a (origin ω s r)) ≤ 1) :
    Separation P z :=
  (h.estimates b hz).accepted hz e he hp hu

end Sites
end RandomLift.Green
end

