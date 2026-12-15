import RandomLift.Full.GeometryFrame

/-!
# Exterior padding of the two-point matrix

The normalized finite operator has isolated vertex values m off the
patch. Changing the exterior diagonal to −z affects exactly those entries.
-/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace RandomLift.Local
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} (ω : Lift H N) (r : ℕ) (x y : Site V N) (m : Physical H)
    {z : ℂ} {G : SimpleGraph (Site V N)} [DecidableRel G.Adj]
    (hAdj : ∀ u v, G.Adj u v ↔
      u ∈ patch ω r x y ∧ v ∈ patch ω r x y ∧ (liftGraph ω).Adj u v)

include hAdj

theorem slot_calc (i : Site V N) :
    ((slots ω r x y i).card : ℝ) ≤ ((H.degree i.1 : ℝ) - (G.degree i : ℝ)) ∧
    (i ∈ patch ω r x y →
      (∑ e ∈ slots ω r x y i, m.edge z e.1 e.2) +
        (∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1) = ∑ j, m.edge z i.1 j) := by
  let S := (G.neighborFinset i).image Prod.fst
  have hi : Set.InjOn Prod.fst (G.neighborFinset i : Set (Site V N)) := by
    intro a ha b hb he
    have ha' := ((hAdj i a).mp ((G.mem_neighborFinset i a).mp ha)).2.2
    have hb' := ((hAdj i b).mp ((G.mem_neighborFinset i b).mp hb)).2.2
    exact Prod.ext he (by rw [← ha'.2, ← hb'.2, he])
  have hs : S ⊆ H.neighborFinset i.1 := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact (H.mem_neighborFinset i.1 _).mpr
      ((hAdj i w).mp ((G.mem_neighborFinset i w).mp hw)).2.2.1
  have ht : ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1 = ∑ j ∈ S, m.edge z i.1 j :=
    (sum_image hi).symm
  have hc : S.card = G.degree i :=
    (card_image_of_injOn hi).trans (card_neighborFinset_eq_degree _ _)
  have hk : ((H.neighborFinset i.1 \ S).card : ℝ) =
      (H.degree i.1 : ℝ) - (G.degree i : ℝ) := by
    rw [card_sdiff hs, Nat.cast_sub (card_le_card hs),card_neighborFinset_eq_degree,hc]
  rw [← hk]
  by_cases hu : i ∈ patch ω r x y
  · have he : slots ω r x y i = (H.neighborFinset i.1 \ S).image (Prod.mk i.1) := by
      ext e
      obtain ⟨a,b⟩ := e
      by_cases h : a = i.1
      · subst a
        have hd : b ∈ S ↔ H.Adj i.1 b ∧
            (b,edgePerm ω i.1 b i.2) ∈ patch ω r x y := by
          constructor
          · intro h
            obtain ⟨j,hj,hb⟩ := mem_image.mp h
            obtain ⟨_,hp,ha,hv⟩ := (hAdj i j).mp ((G.mem_neighborFinset i j).mp hj)
            subst b
            exact ⟨ha, by rw [hv]; exact hp⟩
          · rintro ⟨ha,hb⟩
            exact mem_image.mpr ⟨(b,edgePerm ω i.1 b i.2),
              (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr ⟨hu,hb,ha,rfl⟩),rfl⟩
        simp [slots,hu,hd]; tauto
      · simp [slots,h,Ne.symm h]
    have hin : Function.Injective (Prod.mk i.1 : V → V × V) := fun _ _ h =>
      congrArg Prod.snd h
    rw [he, card_image_of_injective _ hin, sum_image hin.injOn,ht]
    refine ⟨le_rfl,fun _ => ?_⟩
    dsimp only
    rw [sum_sdiff hs]
    exact sum_subset (subset_univ _) fun j _ hj => m.off _ _ _ fun h =>
      hj ((H.mem_neighborFinset _ _).mpr h)
  · have he : slots ω r x y i = ∅ := by simp [slots,hu]
    simp [he,hu]

theorem fill_ext (hz : 0 < z.im) (i j : Site V N) :
    (ext ω r x y z (m.edge z))⁻¹ i j =
      if i=j ∧ j ∉ patch ω r x y then -1/z else (fill m z G)⁻¹ i j := by
  let F := fill m z G
  let E := ext ω r x y z (m.edge z)
  have hsub : G ≤ liftGraph ω := fun u v h => ((hAdj u v).mp h).2.2
  have hf : IsUnit F := fill_unit m hz hsub
  have he : IsUnit E := physical_unit ω r m z hz x y
  have ha : cutMatrix ω r x y = G.adjMatrix ℂ := by
    ext u v
    simp [cutMatrix,adjacency,adjMatrix_apply,hAdj,ite_and]
  let v := fun k => F⁻¹ k j
  have hv (k : Site V N) : (F *ᵥ v) k = if k=j then 1 else 0 := by
    change (F * F⁻¹) k j = _
    rw [F.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hf),Matrix.one_apply]
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  let w := fun k => if k=j ∧ j ∉ patch ω r x y then -1/z else v k
  have hw (k : Site V N) (hk : k ∈ patch ω r x y) : w k = v k :=
    if_neg fun h => h.2 (h.1 ▸ hk)
  have hsolve : E *ᵥ w = fun k => (1 : Matrix (Site V N) (Site V N) ℂ) k j := by
    funext k
    have hh := hv k
    rw [show F = fill m z G from rfl,fill_action] at hh
    rw [show E = ext ω r x y z (m.edge z) from rfl, ext, Tree.extension,ha,
      Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,adjMatrix_mulVec_apply,
      Matrix.one_apply]
    have hs : ∑ l ∈ G.neighborFinset k, w l = ∑ l ∈ G.neighborFinset k, v l :=
      sum_congr rfl fun l hl => hw l ((hAdj k l).mp ((G.mem_neighborFinset _ _).mp hl)).2.1
    rw [hs]
    by_cases hk : k ∈ patch ω r x y
    · rw [hw k hk]
      have h₁ := (slot_calc ω r x y m (z := z) hAdj k).2 hk
      have h₂ := m.vdyson z hz k.1
      rw [neg_div] at h₂
      simp only [Function.uncurry]
      linear_combination hh - v k * h₁ + v k * h₂
    · have hem : G.neighborFinset k = ∅ := by ext l; simp [hAdj,hk]
      have hslot : slots ω r x y k = ∅ := by simp [slots,hk]
      rw [hem,hslot,sum_empty,sum_empty,add_zero,zero_sub]
      by_cases hkj : k = j
      · subst k
        simp only [w,if_pos, hk, and_self, true_and,not_false_eq_true]
        field_simp
      · rw [if_neg hkj] at hh ⊢
        rw [hem,sum_empty,sum_empty,zero_add,add_zero] at hh
        have hn := norm_pos_iff.mp ((m.vpos z hz k.1).trans_le (Complex.im_le_norm _))
        have heq := (mul_eq_zero.mp hh).resolve_left (one_div_ne_zero hn)
        simp [w,hkj,heq]
  have hw' := congrArg (fun t => E⁻¹ *ᵥ t) hsolve
  dsimp only at hw'
  rw [Matrix.mulVec_mulVec,E.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp he),
    Matrix.one_mulVec] at hw'
  have h := congrFun hw' i
  change w i = (E⁻¹ * (1 : Matrix (Site V N) (Site V N) ℂ)) i j at h
  rw [mul_one] at h
  exact h.symm

end RandomLift.Local

