import RandomLift.Full.TreeEntry

/-! The finite operator obtained by filling every deleted neighbour with its
physical cavity value. The diagonal loss counts precisely the missing slots. -/

noncomputable section
open Matrix SimpleGraph Finset
namespace RandomLift.Local
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} {N : ℕ}

/-- Physical operator on a spanning subgraph of the lift. -/
def fill (m : Physical H) (z : ℂ) (G : SimpleGraph (Site V N)) [DecidableRel G.Adj] :=
  G.adjMatrix ℂ - diagonal (fun i => -1 / m.vertex z i.1 -
    ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1)

theorem fill_action (m : Physical H) (z : ℂ) (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] (v : Site V N → ℂ) (i : Site V N) :
    (fill m z G *ᵥ v) i = (∑ j ∈ G.neighborFinset i, v j) +
      (1 / m.vertex z i.1 + ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1) * v i := by
  rw [fill, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, adjMatrix_mulVec_apply]
  ring

theorem fill_symm (m : Physical H) (z : ℂ) (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] : (fill m z G).IsSymm := by
  rw [fill, Matrix.IsSymm, Matrix.transpose_sub, diagonal_transpose, transpose_adjMatrix]

variable [DecidableRel H.Adj] {ω : Lift H N} {G : SimpleGraph (Site V N)}
    [DecidableRel G.Adj] {z : ℂ}

theorem fill_loss (m : Physical H) (hz : 0 < z.im) (hG : G ≤ liftGraph ω)
    {c : ℝ} (hl : ∀ i j, H.Adj i j → c ≤ (m.edge z i j).im) (i : Site V N) :
    z.im + c * ((H.degree i.1 : ℝ) - (G.degree i : ℝ)) ≤
      (-1 / m.vertex z i.1 - ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1).im := by
  let S := (G.neighborFinset i).image Prod.fst
  have hi : Set.InjOn Prod.fst (G.neighborFinset i : Set (Site V N)) := by
    intro a ha b hb he
    have ha' := hG ((G.mem_neighborFinset i a).mp ha)
    have hb' := hG ((G.mem_neighborFinset i b).mp hb)
    exact Prod.ext he (by rw [← ha'.2, ← hb'.2, he])
  have hs : S ⊆ H.neighborFinset i.1 := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact (H.mem_neighborFinset i.1 _).mpr (hG ((G.mem_neighborFinset i w).mp hw)).1
  have hsum : ∑ j, m.edge z i.1 j = ∑ j ∈ H.neighborFinset i.1, m.edge z i.1 j := by
    rw [neighborFinset_eq_filter, Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : H.Adj i.1 j <;> simp [h,m.off z i.1 j]
  have ht : ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1 = ∑ j ∈ S, m.edge z i.1 j :=
    (sum_image hi).symm
  rw [m.vdyson z hz i.1, hsum,ht,add_sub_assoc, ← sum_sdiff_eq_sub hs,
    Complex.add_im, Complex.im_sum]
  apply add_le_add_left
  have hc := card_le_card hs
  have hb := sum_le_sum (s := H.neighborFinset i.1 \ S) (fun j hj =>
    hl i.1 j ((H.mem_neighborFinset i.1 j).mp (mem_sdiff.mp hj).1))
  rw [sum_const, nsmul_eq_mul, card_sdiff hs, Nat.cast_sub hc, card_neighborFinset_eq_degree,
    show S.card = G.degree i from (card_image_of_injOn hi).trans
      (card_neighborFinset_eq_degree _ _),mul_comm] at hb
  exact hb

theorem fill_lower (m : Physical H) (hz : 0 < z.im) (hG : G ≤ liftGraph ω)
    {c : ℝ} (hl : ∀ i j, H.Adj i j → c ≤ (m.edge z i j).im) (i : Site V N) :
    c * ((H.degree i.1 : ℝ) - (G.degree i : ℝ)) ≤
      (-1 / m.vertex z i.1 - ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1).im :=
  (le_add_of_nonneg_left hz.le).trans (fill_loss m hz hG hl i)

theorem fill_unit (m : Physical H) (hz : 0 < z.im) (hG : G ≤ liftGraph ω) :
    IsUnit (fill m z G) := by
  let d (i : Site V N) := -1 / m.vertex z i.1 - ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1
  have hd (i : Site V N) : 0 < (d i).im := by
    have h := fill_loss m hz hG (fun i j hij => (m.epos z hz i j hij).le) i
    rw [zero_mul,add_zero] at h
    exact hz.trans_le h
  have ha : (G.adjMatrix ℂ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [adjMatrix_apply, G.adj_comm]
    split <;> simp
  apply matrix_isUnit_of_form
  intro u hu
  change (star u ⬝ᵥ ((G.adjMatrix ℂ - diagonal d) *ᵥ u)).im ≠ 0
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hermitian_form_real ha, zero_sub,
    neg_ne_zero, dotProduct, Complex.im_sum]
  have he (j : Site V N) : (star u j * (diagonal d *ᵥ u) j).im = (d j).im * ‖u j‖^2 := by
    rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_left_comm,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_zero, zero_add]
  simp only [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  exact (sum_pos' (f := fun j => (d j).im * ‖u j‖^2) (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hd i) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩).ne'

end RandomLift.Local
end
