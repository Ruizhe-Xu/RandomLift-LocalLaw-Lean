import RandomLift.Full.PlacedInterior
import RandomLift.Full.CollarReturn

/-!
# The old terminal block on an actual switching chart

The inverse of the frozen enlarged collar has a uniformly bounded row
sum. On the old terminal coordinates it is the inverse empirical diagonal
plus the exact oriented residual. The two inverse perturbation estimates
then give the original effective energy bounds.
-/

noncomputable section
open Matrix Finset SimpleGraph RandomLift.Sampling RandomLift.Local
open scoped Classical Matrix.L2OpNorm

namespace RandomLift.Green.Sites

variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Site V N} {B ε : ℝ}

def shellRow (H : SimpleGraph V) [DecidableRel H.Adj] (z : ℂ) (B : ℝ) : ℝ :=
  H.maxDegree + (‖z‖ + (Fintype.card V * B + H.maxDegree * B))

theorem frozen_row {G : SimpleGraph (Site V N)} [DecidableRel G.Adj] (hs : G ≤ liftGraph ω)
    (hB : 0 ≤ B) (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B) (i : Site V N) :
    (∑ j, ‖frozen G (Qedge ω z) z i j‖) ≤ shellRow H z B := by
  have hd : (G.degree i : ℝ) ≤ H.maxDegree := by
    apply Nat.cast_le.mpr
    exact (degree_le_of_le hs).trans ((lift_degree ω i).le.trans (H.degree_le_maxDegree _))
  have ha : (∑ j, ‖G.adjMatrix ℂ i j‖) ≤ (H.maxDegree : ℝ) := by
    simpa [adjMatrix_apply,apply_ite norm,← Finset.sum_filter,← neighborFinset_eq_filter]
      using hd
  let q := Qedge ω z
  have hc : ‖complement G q i‖ ≤ Fintype.card V * B + H.maxDegree * B := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply (norm_sum_le _ _).trans
      simpa using (Finset.sum_le_sum (s := univ) fun j _ => hq i.1 j)
    · apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hd hB)
      simpa using (Finset.sum_le_sum (s := G.neighborFinset i) fun j _ => hq i.1 j.1)
  let f := fun j => z + complement G q j
  have he : (∑ j, ‖diagonal f i j‖) = ‖z + complement G q i‖ := by
    simp [diagonal_apply,apply_ite norm,f]
  apply le_trans (b := (∑ j, ‖G.adjMatrix ℂ i j‖) + (∑ j, ‖diagonal f i j‖))
  · rw [← sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => norm_sub_le _ _
  rw [he]
  exact add_le_add ha ((norm_add_le _ _).trans (add_le_add le_rfl hc))

variable (P : Sites κ ν ω s r x y)

def augment : Groups J ⊕ κ → Site V N := P.f ∘ P.shell

def enlarged : SimpleGraph (Site V N) where
  Adj i j := i ∈ Set.range P.augment ∧ j ∈ Set.range P.augment ∧ (liftGraph ω).Adj i j
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := fun _ h => h.2.2.ne rfl

def head (i : Groups J) := P.augment (.inl i)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem augment_injective : Function.Injective P.augment := P.inj.comp P.shell_injective

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem head_out (i : Groups J) : P.head i ∉ Set.range P.core := by
  rintro ⟨j,h⟩
  exact Sum.inr_ne_inl (P.augment_injective (a₁ := .inr j) (a₂ := .inl i) h)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem head_orig (i : Groups J) : P.head i = Sampling.target ω s r (i,P.a) := by
  rw [P.targets]; rfl

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem tail_orig (i : Groups J) : P.core (P.tail i) = origin ω s r (i,P.a) := by
  rw [P.origins,Function.comp_apply,(P.hv _ _ _).mpr ⟨rfl,rfl⟩]; rfl

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem head_adj (i : Groups J) : (liftGraph ω).Adj (P.core (P.tail i)) (P.head i) := by
  rw [P.head_orig,P.tail_orig]
  exact Chart.edge _ _ _ _ _

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem head_Q (i : Groups J) (z : ℂ) :
    frozenQ ω z r i = Qedge ω z (P.core (P.tail i)).1 (P.head i).1 := by
  rw [P.head_orig,P.tail_orig]
  cases h : r i <;> simp [frozenQ,origin,Sampling.target,firstSite,secondSite,h]

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem head_neighbors (h : Core.UniqueHeads ω (Set.range P.core)) (i : Groups J) :
    P.enlarged.neighborFinset (P.head i) = {P.core (P.tail i)} := by
  ext v
  rw [mem_neighborFinset,mem_singleton]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,ha⟩
    rcases j with j | j
    · exact (ha.ne (h ⟨_,rfl⟩ ⟨_,rfl⟩ (P.head_out i) (P.head_out j)
        (P.head_adj i) (P.head_adj j) (Or.inr ha)).2).elim
    · exact (h ⟨j,rfl⟩ ⟨_,rfl⟩ (P.head_out i) (P.head_out i) ha.symm
        (P.head_adj i) (Or.inl rfl)).1
  · rintro rfl
    exact ⟨⟨.inl i,rfl⟩,⟨.inr (P.tail i),rfl⟩,(P.head_adj i).symm⟩


omit [DecidableEq α] in
theorem head_residual (h : Core.UniqueHeads ω (Set.range P.core)) (z : ℂ) (i j : Groups J) :
    ‖frozen P.enlarged (Qedge ω z) z (P.head i) (P.head j) -
      (if i=j then (frozenQ ω z r i)⁻¹ else 0)‖ ≤ residue ω z := by
  have hn : ¬ P.enlarged.Adj (P.head i) (P.head j) := by
    intro ha
    have hm := (P.enlarged.mem_neighborFinset _ _).mpr ha
    rw [P.head_neighbors h,mem_singleton] at hm
    exact P.head_out j ⟨_,hm.symm⟩
  rw [frozen,sub_apply,adjMatrix_apply,if_neg hn,diagonal_apply]
  by_cases he : i=j
  · subst j
    rw [if_pos rfl,if_pos rfl,P.head_Q i z,complement,P.head_neighbors h,sum_singleton,
      ← Finset.sum_erase_add _ _ (mem_univ (P.core (P.tail i)).1),add_sub_cancel_right]
    have hr := residue_bound ω z (P.head_adj i).1
    unfold Residual.edgeR Algebra.residual outgoingExcept at hr
    rw [neg_div,one_div] at hr
    convert hr using 2
    ring
  · have hne : P.head i ≠ P.head j := fun hh => he (Sum.inl.inj (P.augment_injective hh))
    rw [if_neg he,if_neg hne,sub_zero,sub_zero,norm_zero]
    exact max₀_nonneg _ _

omit [DecidableEq α] in
theorem shell_piece (hu : IsUnit (frozen P.enlarged (Qedge ω z) z)) :
    let A := frozen P.enlarged (Qedge ω z) z
    IsUnit (A.submatrix P.augment P.augment) ∧
      (A.submatrix P.augment P.augment)⁻¹ = A⁻¹.submatrix P.augment P.augment := by
  apply inverse_piece hu P.augment_injective
  intro i j hj
  have hne : P.augment i ≠ j := fun he => hj ⟨_,he⟩
  have hn : ¬ P.enlarged.Adj (P.augment i) j := fun ha => hj ha.2.1
  simp [frozen,adjMatrix_apply,hn,diagonal_apply,hne]

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem shell_row (hB : 0 ≤ B) (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B)
    (i : Groups J ⊕ κ) :
    (∑ j, ‖frozen P.enlarged (Qedge ω z) z (P.augment i) (P.augment j)‖) ≤ shellRow H z B := by
  let g := fun j => ‖frozen P.enlarged (Qedge ω z) z (P.augment i) j‖
  calc
    _ = ∑ j ∈ univ.image P.augment, g j := by
      rw [sum_image P.augment_injective.injOn]
    _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _
    _ ≤ _ := frozen_row (G := P.enlarged) (fun _ _ h => h.2.2) hB hq _

private theorem diagonal_inverse {I : Type} [Fintype I] [DecidableEq I]
    {q : I → ℂ} (hq : ∀ i, q i ≠ 0) :
    IsUnit (diagonal q) ∧ (diagonal q)⁻¹ = diagonal (fun i => (q i)⁻¹) := by
  have h : diagonal q * diagonal (fun i => (q i)⁻¹) = 1 := by
    ext i j
    by_cases he : i=j
    · subst j; simp [hq]
    · simp [diagonal_apply,he,Matrix.one_apply]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h),
    Matrix.inv_eq_right_inv h⟩

omit [DecidableEq α] in
/-- B.original on the actual old-site chart. The comparison input concerns
the enlarged collar, before choosing any rematching. -/
theorem original_shell (h : Core.UniqueHeads ω (Set.range P.core)) (hz : 0 < z.im)
    (hu : IsUnit (frozen P.enlarged (Qedge ω z) z))
    (hc : ∀ u ∈ Set.range P.augment, ∀ v ∈ Set.range P.augment,
      ‖green (adjacency ω) z u v - (frozen P.enlarged (Qedge ω z) z)⁻¹ u v‖ ≤ ε)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (had : ∀ i j, H.Adj i j → Qedge ω z i j ≠ 0) (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B)
    (hs : shellRow H z B * Fintype.card (Groups J ⊕ κ) * ε ≤ 1/2)
    (ht : B * Fintype.card (Groups J) * (2*(shellRow H z B)^2*ε + residue ω z) ≤ 1/2) :
    let D := shellRow H z B
    ‖(P.shellMatrix z)⁻¹‖ ≤ 2*D ∧
    (∀ i j, ‖(P.oldH z)⁻¹ i j - (if i=j then (frozenQ ω z r i)⁻¹ else 0)‖ ≤
      2*D^2*ε + residue ω z) ∧
    (∀ i j, ‖P.oldH z i j - (if i=j then frozenQ ω z r i else 0)‖ ≤
      2*B^2*(2*D^2*ε + residue ω z)) := by
  let A := frozen P.enlarged (Qedge ω z) z
  let T := A.submatrix P.augment P.augment
  let Z := P.shellMatrix z
  let f : Groups J → Groups J ⊕ κ := Sum.inl
  have ht₀ : IsUnit T := (P.shell_piece hu).1
  have ht₁ : IsUnit T⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr ht₀
  have ht₂ : T⁻¹⁻¹ = T := T.nonsing_inv_nonsing_inv ((T.isUnit_iff_isUnit_det).mp ht₀)
  have hts : T⁻¹.IsSymm := by
    have ht' : T.IsSymm := by
      ext i j
      simp only [T,A,frozen,transpose_apply,submatrix_apply,sub_apply,adjMatrix_apply,
        diagonal_apply, P.enlarged.adj_comm]
      by_cases he : P.augment i = P.augment j
      · rw [he]
      · simp [he,Ne.symm he]
    rw [Matrix.IsSymm,transpose_nonsing_inv,ht'.eq]
  have hzs : Z.IsSymm := by
    ext i j
    exact (green_symm (adjacency_symm ω) z).apply _ _
  have hC : 0 ≤ shellRow H z B := by unfold shellRow; positivity
  have hp : ∀ i, ∑ j, ‖T⁻¹⁻¹ i j‖ ≤ shellRow H z B := by
    rw [ht₂]
    exact P.shell_row hB hq
  have hcmp (i j) : ‖Z i j - T⁻¹ i j‖ ≤ ε := by
    rw [show T⁻¹ = A⁻¹.submatrix P.augment P.augment from (P.shell_piece hu).2]
    exact hc _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  have hn (i : Groups J) : frozenQ ω z r i ≠ 0 := by
    rw [P.head_Q]
    exact had _ _ (P.head_adj i).1
  have hb (i : Groups J) : ‖frozenQ ω z r i‖ ≤ B := by
    rw [P.head_Q]
    exact hq _ _
  obtain ⟨hdu,hdi⟩ := diagonal_inverse hn
  have hr (i j : Groups J) :
      ‖T⁻¹⁻¹ (f i) (f j) - (diagonal (frozenQ ω z r))⁻¹ i j‖ ≤ residue ω z := by
    rw [ht₂,hdi,diagonal_apply]
    exact P.head_residual h z i j
  obtain ⟨_,hb',_,h₁,h₂⟩ := Boundary.original f ht₁ hts hzs hC hB hε
    (max₀_nonneg _ _) hp hcmp hdu hb hr hs ht
  have he : Z⁻¹.submatrix f f = (P.oldH z)⁻¹ := (P.shell_restriction hz).2.symm
  have hei := (P.oldH z).nonsing_inv_nonsing_inv
    ((Matrix.isUnit_iff_isUnit_det _).mp (P.shell_restriction hz).1)
  rw [he,hdi] at h₁
  rw [he,hei] at h₂
  exact ⟨hb',fun i j => by simpa only [diagonal_apply] using h₁ i j,
    fun i j => by simpa only [diagonal_apply] using h₂ i j⟩


omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem augment_range {F : Finset (Site V N)} (e : ↥F ≃ Groups J ⊕ κ)
    (he : ∀ i, P.f (P.shell (e i)) = i.val) : Set.range P.augment = (F : Set (Site V N)) := by
  ext u
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    change P.f (P.shell (e i)) ∈ F
    rw [he]; exact i.property
  · intro hu
    exact ⟨e ⟨u,hu⟩,he _⟩

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem enlarged_realm {S : Set (Site V N)} {d i : ℕ} (he : Core.Enclosed ω d i S)
    (hr : Set.range P.augment = collarSet ω S i) :
    Realm ω P.enlarged (6*d) := by
  have h (v w) : P.enlarged.Adj v w ↔
      v ∈ collarSet ω S i ∧ w ∈ collarSet ω S i ∧ (liftGraph ω).Adj v w := by
    rw [← hr]; rfl
  obtain ⟨hd,hc⟩ := he.geometry h
  exact ⟨fun _ _ h => h.2.2,hd,hc⟩

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem enlarged_unit {S : Set (Site V N)} {d i : ℕ} {m : Physical H} {c L M C β K : ℝ}
    (he : Core.Enclosed ω d i S) (hr : Set.range P.augment = collarSet ω S i)
    (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (hs : directed ω m z * (pathLength (6*d) * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    IsUnit (frozen P.enlarged (Qedge ω z) z) := by
  have hm := P.enlarged_realm he hr
  obtain ⟨p⟩ := hm.exists_frame hz reg
  have hd : 0 ≤ directed ω m z := max₀_nonneg _ _
  refine (hm.perturbed hz reg p hd hs (frozen_change hz m _ _) ?_).1
  intro v
  exact (complement_bound hm.sub m ω z v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr (starting_pos _).le)) hd)

end RandomLift.Green.Sites
end
