import RandomLift.Full.Height
import RandomLift.Full.Kernel

/-! Empirical short-step estimates. Lower bounds for the old denominators
are propagated, so there is no a priori event imposed at the destination. -/
noncomputable section
open Finset
namespace RandomLift.Local
open Continuation Scale Algebra Residual

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {m : Physical H} {r : ℕ} {z w : ℂ}
  {M C D R c b e : ℝ}

theorem max_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hc : 0 ≤ c) (h : ∀ i, f i ≤ g i + c) : max₀ s f ≤ max₀ s g + c :=
  max₀_le (add_nonneg (max₀_nonneg ..) hc)
    fun i hi => (h i).trans (add_le_add (le_max₀ g hi) le_rfl)

theorem drift (m : Physical H) (deg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) (hw : 0 < w.im)
    (hM : 0 ≤ M) (hu : ∀ i j, H.Adj i j → ‖m.edge z i j‖ ≤ M)
    (hv : ∀ i j, H.Adj i j → ‖m.edge w i j‖ ≤ M) (i j : V) :
    ‖m.edge w i j - m.edge z i j‖ ≤ ‖z-w‖ / min z.im w.im * M := by
  by_cases h : H.Adj i j
  · have h₁ := overlap_le (m.epos z hz i j h) (m.epos w hw i j h)
    rw [norm_sub_rev]
    refine (m.edge_variation deg hz hw h).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (lt_min hz hw)
      (overlap_min hz hw)) (by linarith [(Complex.im_le_norm _).trans (hu i j h),
        (Complex.im_le_norm _).trans (hv i j h)])
      (Tree.overlap_pos (m.epos z hz i j h) (m.epos w hw i j h)).le
      (div_nonneg (norm_nonneg _) (lt_min hz hw).le)
  rw [m.off _ _ _ h,m.off _ _ _ h,sub_self,norm_zero]
  exact mul_nonneg (div_nonneg (norm_nonneg _) (lt_min hz hw).le) hM

theorem directed_step (h : ∀ i j, ‖Qedge ω w i j - Qedge ω z i j‖ ≤ e)
    (hm : ∀ i j, ‖m.edge w i j - m.edge z i j‖ ≤ b) (hb : 0 ≤ e+b) :
    directed ω m w ≤ directed ω m z + (e+b) := by
  refine max_add _ _ _ hb ?_
  rintro ⟨i,j⟩
  dsimp only
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (Qedge ω w i j) (Qedge ω z i j) (m.edge w i j)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Qedge ω z i j) (m.edge z i j) (m.edge w i j)
  rw [norm_sub_rev (m.edge z i j)] at h₂
  linarith only [h₁,h₂,h i j,hm i j]

theorem tail_step (p q : Weight V) (he : 0 ≤ e) (h : ∀ i j, ‖p i j - q i j‖ ≤ e)
    (i j : V) :
    ‖outgoingExcept p i j - outgoingExcept q i j‖ ≤ Fintype.card V * e := by
  rw [outgoingExcept,outgoingExcept,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hv := sum_le_sum (s := univ.erase i) (fun k _ => h j k)
  rw [sum_const,nsmul_eq_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) he)

theorem residue_step (hc : 0 < c) (he : 0 ≤ e)
    (hl : ∀ i j, H.Adj i j → c ≤ ‖Qedge ω z i j‖)
    (hk : ∀ i j, H.Adj i j → c ≤ ‖Qedge ω w i j‖)
    (h : ∀ i j, ‖Qedge ω w i j - Qedge ω z i j‖ ≤ e) :
    residue ω w ≤ residue ω z + (e/c^2 + ‖z-w‖ + Fintype.card V * e) := by
  refine max_add _ _ _ (by positivity) ?_
  rintro ⟨i,j⟩
  dsimp only
  by_cases hij : H.Adj i j
  · simp only [if_pos hij]
    have hn := norm_pos_iff.mp (hc.trans_le (hl i j hij))
    have hn' := norm_pos_iff.mp (hc.trans_le (hk i j hij))
    have hd : edgeR ω w i j - edgeR ω z i j =
        (Qedge ω w i j - Qedge ω z i j)/(Qedge ω w i j * Qedge ω z i j) +
        (z-w) - (outgoingExcept (Qedge ω w) i j - outgoingExcept (Qedge ω z) i j) := by
      unfold edgeR Algebra.residual
      field_simp
      ring
    apply sub_le_iff_le_add'.mp
    refine (norm_sub_norm_le _ _).trans ?_
    rw [hd]
    refine (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) (tail_step _ _ he h i j))
    rw [norm_div,norm_mul]
    exact div_le_div₀ he (h i j) (by positivity) (by
      rw [sq]; exact mul_le_mul (hk i j hij) (hl i j hij) hc.le (norm_nonneg _))
  simp only [if_neg hij,zero_add]
  positivity

theorem discrepancy_step (h : ∀ i j, ‖Qedge ω w i j - Qedge ω z i j‖ ≤ e)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hg : ∀ x y, ‖green (adjacency ω) w x y - green (adjacency ω) z x y‖ ≤ b)
    (hz : Admissible ω r z) (hw : Admissible ω r w)
    (mz : ∀ x y, Mass ω r x y z (Qedge ω z) M)
    (mw : ∀ x y, Mass ω r x y w (Qedge ω w) M)
    (sz : ∀ x y, ∑ u, ‖(ext ω r x y z (Qedge ω z))⁻¹ u y‖^2 ≤ D)
    (sw : ∀ x y, ∑ u, ‖(ext ω r x y w (Qedge ω w))⁻¹ x u‖^2 ≤ D) :
    discrepancy ω r w ≤ discrepancy ω r z + (b + (e*M + ‖z-w‖ * D)) := by
  refine max_add _ _ _ (by positivity) ?_
  rintro ⟨x,y⟩
  dsimp only
  have hd (i : Site V N) := Tree.slotVariation (slots ω r x y)
    (q := Function.uncurry (Qedge ω w)) (p := Function.uncurry (Qedge ω z))
    (fun a => h a.1 a.2) w z i
  have hk := Tree.zchange (b := fun i => ((slots ω r x y i).card : ℝ)) x y
    (hw.2 x y) (hz.2 x y) (Tree.extensionDifference _ _ _ _ _ _)
    (fun i => by positivity) he (norm_nonneg (w-z)) hd (mw x y).1 (mz x y).2 (sw x y) (sz x y)
  rw [norm_sub_rev w z, norm_sub_rev] at hk
  unfold localEntry
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (green (adjacency ω) w x y)
    (green (adjacency ω) z x y) ((ext ω r x y w (Qedge ω w))⁻¹ x y)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (green (adjacency ω) z x y)
    ((ext ω r x y z (Qedge ω z))⁻¹ x y) ((ext ω r x y w (Qedge ω w))⁻¹ x y)
  linarith only [h₁,h₂,hg x y,hk]

variable [NeZero N]

theorem means_step (h : ∀ x y, ‖green (adjacency ω) w x y - green (adjacency ω) z x y‖ ≤ b) :
    (∀ i, ‖Qvertex ω w i - Qvertex ω z i‖ ≤ b) ∧
    (∀ i j, H.Adj i j → ‖pairAvg ω w i j - pairAvg ω z i j‖ ≤ b) := by
  constructor
  · intro i
    rw [← mean_diag,← mean_diag,← mean_sub]
    exact norm_mean_le fun a => h (i,a) (i,a)
  · intro i j hij
    rw [← mean_middle _ _ _ _ hij,← mean_middle _ _ _ _ hij,← mean_sub]
    exact norm_mean_le fun a => h (i,a) (j,edgePerm ω i j a)

theorem edge_step (hz : 0 < z.im) (hw : 0 < w.im) (hc : 0 < c) (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hl : ∀ i, c ≤ ‖Qvertex ω w i‖)
    (hq : ∀ i j, H.Adj i j → ‖Qedge ω z i j‖ ≤ M)
    (h : ∀ x y, ‖green (adjacency ω) w x y - green (adjacency ω) z x y‖ ≤ b)
    (i j : V) :
    ‖Qedge ω w i j - Qedge ω z i j‖ ≤ (b+b*M)/c := by
  by_cases hij : H.Adj i j
  · obtain ⟨hu,hp⟩ := means_step h
    have h₁ := hp i j hij
    rw [pairAvg_eq ω hw,pairAvg_eq ω hz] at h₁
    have hm := mul_le_mul (hu i) (hq i j hij) (norm_nonneg _) hb
    rw [← norm_mul] at hm
    have hd : Qvertex ω w i * (Qedge ω w i j - Qedge ω z i j) =
        -((-Qvertex ω w i * Qedge ω w i j) - (-Qvertex ω z i * Qedge ω z i j)) -
        (Qvertex ω w i - Qvertex ω z i) * Qedge ω z i j := by ring
    rw [le_div_iff₀ hc,mul_comm]
    refine (mul_le_mul_of_nonneg_right (hl i) (norm_nonneg _)).trans ?_
    rw [← norm_mul,hd]
    exact (norm_sub_le ..).trans (add_le_add (by rw [norm_neg]; exact h₁) hm)
  rw [Qedge_of_nonedge _ _ hij,Qedge_of_nonedge _ _ hij,sub_self,norm_zero]
  positivity

end RandomLift.Local
