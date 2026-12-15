import RandomLift.Full.GeometryFrame

/-!
# Exponential decay through two edge updates

An estimate is witnessed by a walk of at least the distance between the
endpoints. This convention forces entries between components to vanish.
-/
noncomputable section
open Finset Matrix SimpleGraph
open scoped Classical
namespace RandomLift.Local

def growth (b K β : ℝ) := b + K*b*b/β
def propagation (L K β : ℝ) := growth (growth (L/β) K β) K β

def Decays {ι : Type*} (G : SimpleGraph ι) (W : ι → ι → ℝ) (b β : ℝ) : Prop :=
  ∀ i j, 0 < W i j → ∃ p : G.Walk i j, W i j ≤ b * β ^ p.length

section Grow
variable {ι : Type*} {G F : SimpleGraph ι} {W : ι → ι → ℝ} {b K β : ℝ}

theorem Decays.remote (h : Decays G W b β) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    {i j : ι} {ℓ : ℕ} (hfar : G.Reachable i j → ℓ ≤ G.dist i j) :
    W i j ≤ b * β ^ ℓ := by
  by_cases hp : 0 < W i j
  · obtain ⟨p,hw⟩ := h i j hp
    exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ hβ'
      ((hfar p.reachable).trans (G.dist_le p))) hb)
  · exact (le_of_not_gt hp).trans (by positivity)

theorem Decays.expand (h : Decays G W b β) (hb : 0 ≤ b) (hK : 0 ≤ K) (hβ : 0 < β) :
    Decays G W (growth b K β) β := by
  intro i j hpos
  obtain ⟨p,hp⟩ := h i j hpos
  exact ⟨p, hp.trans (mul_le_mul_of_nonneg_right
    (show b ≤ growth b K β from le_add_of_nonneg_right (by positivity)) (by positivity))⟩

theorem Decays.close (h : Decays F W b β)
    (hw : ∀ i j, 0 ≤ W i j) (hb : 0 ≤ b) (hK : 0 ≤ K) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hF : F ≤ G) {u v : ι} (huv : G.Adj u v) :
    Decays G (Tree.close W u v K) (growth b K β) β := by
  intro i j hpos
  let T := K * Tree.leg W u v i * Tree.leg W u v j
  have lift (a d : ι) (hp : 0 < W a d) :
      ∃ p : G.Walk a d, W a d ≤ b * β ^ p.length := by
    obtain ⟨p,hp'⟩ := h a d hp
    exact ⟨p.mapLe hF, by simpa using hp'⟩
  have choice (a : ι) : ∃ w, (w=u ∨ w=v) ∧ Tree.leg W u v a = W a w := by
    rcases le_total (W a u) (W a v) with ht|ht
    · exact ⟨v,Or.inr rfl,max_eq_right ht⟩
    · exact ⟨u,Or.inl rfl,max_eq_left ht⟩
  have cross (ht : 0 < T) : ∃ q : G.Walk i j, T ≤ K*b*b/β * β^q.length := by
    obtain ⟨x,hx,he⟩ := choice i
    obtain ⟨y,hy,he'⟩ := choice j
    have ht' : 0 < K * W i x * W j y := by rwa [← he,← he']
    obtain ⟨p,hp⟩ := lift i x (pos_of_mul_pos_right
      (pos_of_mul_pos_left ht' (hw _ _)) hK)
    obtain ⟨q,hq⟩ := lift j y (pos_of_mul_pos_right ht' (mul_nonneg hK (hw _ _)))
    have ha : x=y ∨ G.Adj x y := by
      rcases hx with rfl|rfl <;> rcases hy with h|h <;> subst_vars <;>
        first | exact Or.inl rfl | exact Or.inr huv | exact Or.inr huv.symm
    obtain ⟨t,ht₁⟩ : ∃ t : G.Walk x y, t.length ≤ 1 := by
      rcases ha with rfl|ha
      · exact ⟨.nil,by simp⟩
      · exact ⟨.cons ha .nil,by simp⟩
    refine ⟨p.append (t.append q.reverse), ?_⟩
    have hlen : (p.append (t.append q.reverse)).length ≤ p.length + q.length + 1 := by
      rw [Walk.length_append,Walk.length_append,Walk.length_reverse]
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hβ.le hβ' hlen) (by positivity))
    unfold T
    rw [he,he',pow_succ,pow_add]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hp hK) hq (hw _ _)
      (by positivity)).trans_eq (by field_simp; ring)
  have hreach : G.Reachable i j := by
    by_cases h₀ : 0 < W i j
    · exact (lift i j h₀).choose.reachable
    · change 0 < W i j + T at hpos
      exact (cross (by linarith)).choose.reachable
  obtain ⟨p,_,hp⟩ := hreach.exists_path_of_dist
  refine ⟨p,?_⟩
  rw [hp,growth,add_mul]
  apply add_le_add
  · by_cases h₀ : 0 < W i j
    · obtain ⟨q,hq⟩ := lift i j h₀
      exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ.le hβ'
        (G.dist_le q)) hb)
    · exact (le_of_not_gt h₀).trans (by positivity)
  · by_cases ht : 0 < T
    · obtain ⟨q,hq⟩ := cross ht
      exact hq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hβ.le hβ' (G.dist_le q)) (by positivity))
    · exact (le_of_not_gt ht).trans (by positivity)
end Grow

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω : Lift H N} {m : Physical H} {z : ℂ}
    {G : SimpleGraph (Site V N)} [DecidableRel G.Adj]
    {A : Matrix (Site V N) (Site V N) ℂ} {i j k : Site V N}
    {c L M C D β K : ℝ} {mass : Site V N → ℝ}


namespace Forest
variable (f : Forest ω m z G A) (reg : Constants m z c L M C β K)
include f reg

theorem continuation_decay {u : Site V N} (p : G.Walk i j)
    {h : G.Adj u i} (hp : (Walk.cons h p).IsPath) :
    ‖treeWeight m z p‖^2 * c ≤ (β^p.length)^2 *
      ((m.edge z u.1 i.1).im / ‖m.edge z u.1 i.1‖^2) := by
  induction p generalizing u with
  | nil => simpa [treeWeight,walkFactor] using reg.potential _ _ (f.edge h)
  | @cons i k j h₁ p ih =>
    have hp' := (Walk.cons_isPath_iff _ _).mp hp
    have hne : u ≠ k := fun he => hp'.2 (by
      rw [he,Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
    let e : H.Dart := ⟨(u.1,i.1),f.edge h⟩
    let g : H.Dart := ⟨(i.1,k.1),f.edge h₁⟩
    have hbr := m.branch reg.degree f.upper
    have hs := hbr.step reg.probability (e := e) (f := g)
      (next_dart (f.sub h) (f.sub h₁) hne)
    let a := m.edge z i.1 k.1
    let d := m.edge z u.1 i.1
    rw [sub_sub_cancel] at hs
    change ‖a‖^2 * (a.im / ‖a‖^2) ≤ β^2 * (d.im / ‖d‖^2) at hs
    rw [show treeWeight m z (Walk.cons h₁ p) =
      -a * treeWeight m z p from rfl, norm_mul, norm_neg,mul_pow,mul_assoc,
      Walk.length_cons,pow_succ β,mul_pow]
    refine (mul_le_mul_of_nonneg_left (ih hp'.1) (sq_nonneg _)).trans ?_
    rw [mul_left_comm, mul_assoc ((β ^ p.length)^2)]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem decay (hβ : 0 < β) : Decays G (fun i j => ‖A⁻¹ i j‖) (L/β) β := by
  intro i j hpos
  obtain ⟨p,hp,_⟩ := (f.reachable hpos).exists_path_of_dist
  refine ⟨p,?_⟩
  dsimp only
  cases p with
  | nil =>
    rw [f.diag,Walk.length_nil,pow_zero,mul_one]
    exact (reg.vertex _).trans (le_div_self reg.Ln hβ reg.bl.le)
  | @cons i k j h p =>
    have hn : 0 < ‖m.edge z i.1 k.1‖ :=
      (m.epos _ f.upper _ _ (f.edge h)).trans_le (Complex.im_le_norm _)
    have ht := f.continuation_decay reg p hp
    have hm : 0 < ‖m.vertex z i.1‖ :=
      (m.vpos _ f.upper _).trans_le (Complex.im_le_norm _)
    have hfirst : (m.edge z i.1 k.1).im ≤ (m.vertex z i.1).im / ‖m.vertex z i.1‖ ^ 2 := by
      have he := congrArg Complex.im (m.vdyson z f.upper i.1)
      have he' : (m.vertex z i.1).im / ‖m.vertex z i.1‖^2 =
          z.im + ∑ b, (m.edge z i.1 b).im := by
        simpa [Complex.div_im, neg_div, Complex.normSq_eq_norm_sq, Complex.im_sum] using he
      rw [he']
      refine le_trans ?_ (le_add_of_nonneg_left f.upper.le)
      apply Finset.single_le_sum (f := fun b => (m.edge z i.1 b).im) _ (mem_univ k.1)
      intro b _
      by_cases hab : H.Adj i.1 b
      · exact (m.epos _ f.upper _ _ hab).le
      · simp [m.off _ _ _ hab]
    rw [Walk.length_cons,pow_succ,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hβ.ne']
    apply le_of_sq_le_sq _ (mul_nonneg reg.Ln (pow_nonneg hβ.le _))
    apply le_of_mul_le_mul_left _ reg.cpos
    rw [f.path _ hp, show treeWeight m z (Walk.cons h p) =
      -m.edge z i.1 k.1 * treeWeight m z p from rfl,norm_mul,norm_mul,norm_neg,mul_pow,mul_pow]
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos hn 2)] at ht
    rw [le_div_iff₀ (pow_pos hm 2)] at hfirst
    have hu := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖m.vertex z i.1‖)
    have hv := mul_le_mul_of_nonneg_left (hfirst.trans (reg.upper i.1))
      (sq_nonneg (β^p.length))
    rw [mul_pow]
    linarith only [hu,hv]

end Forest

/-- A one-cycle frame retaining the entrywise estimate needed to propagate
perturbations from the boundary. -/
theorem decay_frame (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (hG : G ≤ liftGraph ω) (hn : ∀ i, 0 ≤ mass i) {r : ℕ}
    (hmass : ∀ i, mass i ≤ (H.degree i.1 : ℝ) - G.degree i) (hβ : 0 < β)
    (hd : ∀ i j, G.dist i j ≤ 4*r+1)
    (hc : G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w t, G.Adj u v ∧ G.Adj w t ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,t)}).IsAcyclic)) :
    ∃ p : Tree.Frame (fill m z G) mass (pathBound L K)
      (edgeMass (edgeBound L K) (edgeMass L (M+L^2) K) K)
      (edgeCut (edgeCut C K) K) (edgeLength (edgeLength (startingLength r))),
      Decays G p.W (propagation L K β) β := by
  have hl := reg.Ln
  have hm := reg.Mn
  have hk := reg.Kn
  have hC := reg.Cn
  have hl' : 0 ≤ edgeBound L K := by unfold edgeBound; positivity
  have hm' : 0 ≤ edgeMass L (M+L^2) K := by unfold edgeMass; positivity
  have hc' : 0 ≤ edgeCut C K := by unfold edgeCut; positivity
  have hd' : 0 ≤ edgeLength (startingLength r) := by unfold edgeLength startingLength; positivity
  have hl₀ : 0 ≤ L/β := by positivity
  have hl₁ : 0 ≤ growth (L/β) K β := by unfold growth; positivity
  have base (F : SimpleGraph (Site V N)) [DecidableRel F.Adj]
      (hF : F ≤ G) (ht : F.IsAcyclic) (hd : ∀ i j, F.dist i j ≤ forestDiameter r) :
      ∃ p : Tree.Frame (fill m z F) mass L (M+L^2) C (startingLength r),
        Decays F p.W (L/β) β := by
    have hsub := hF.trans hG
    have f := filled_forest m hz hsub ht
    have hdiam (i j : Site V N) : (F.dist i j : ℝ) + 1 ≤ startingLength r :=
      add_le_add (Nat.cast_le.mpr (hd i j)) le_rfl
    have ha : (F.adjMatrix ℂ).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp only [adjMatrix_apply, F.adj_comm]
      split <;> simp
    let d := fun i => -1 / m.vertex z i.1 - ∑ j ∈ F.neighborFinset i, m.edge z i.1 j.1
    have hb (i : Site V N) : c*mass i ≤ (d i).im := by
      refine le_trans ?_ (fill_lower m hz hsub reg.edge i)
      apply mul_le_mul_of_nonneg_left _ reg.cpos.le
      refine (hmass _).trans (sub_le_sub_left ?_ _)
      rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      exact (G.mem_neighborFinset _ _).mpr (hF ((F.mem_neighborFinset _ _).mp hj))
    let p := f.frame reg hdiam (mass := mass) (Adj := F.adjMatrix ℂ) (d := d) rfl ha hb
    exact ⟨⟨p.W,p.major,p.symm,p.bounded,
      (fun i => (p.rows i).trans (le_add_of_nonneg_right (sq_nonneg _))),p.cuts⟩, f.decay reg hβ⟩
  rcases hc with ht|⟨u,v,hu,ht⟩|⟨u,v,w,t,hu,hw,hsep,ht⟩
  · obtain ⟨p,hp⟩ := base G le_rfl ht (fun i j => (hd i j).trans (by unfold forestDiameter; omega))
    let q := expand p hl (by positivity) hC (by unfold startingLength; positivity) hk
    exact ⟨expand q hl' hm' hc' hd' hk,(hp.expand hl₀ hk hβ).expand hl₁ hk hβ⟩
  · let F := G.deleteEdges {s(u,v)}
    have hsub : F ≤ G := G.deleteEdges_le _
    have hne : ¬F.Adj v u := by simp [F, deleteEdges_adj, Sym2.eq_iff]
    have hf := filled_forest m hz (hsub.trans hG) ht
    have hclose := hf.close (hG hu.symm) hf.unit rfl rfl rfl rfl (fill_close m z hu)
    have hgap := hf.gap reg (hG hu.symm) hne
    obtain ⟨p,hp⟩ := base F hsub ht (fun i j => (dist_delete_le hd u v i j).trans
      (by unfold forestDiameter; omega))
    let q := p.attach hclose hgap.1 hgap.2 hn hC
    exact ⟨expand q hl' hm' hc' hd' hk,
      (hp.close p.nonneg hl₀ hk hβ reg.bl.le hsub hu).expand hl₁ hk hβ⟩
  · let T := G.deleteEdges {s(u,v)}
    let F := T.deleteEdges {s(w,t)}
    have htG : T ≤ G := G.deleteEdges_le _
    have hfT : F ≤ T := T.deleteEdges_le _
    have hfG := hfT.trans htG
    have hwu : w ≠ u := fun he => hsep (he ▸ Reachable.rfl)
    have hwv : w ≠ v := fun he => hsep (he.symm ▸ hu.reachable)
    have hwt : T.Adj w t := deleteEdges_adj.mpr ⟨hw, by simp [Sym2.eq_iff,hwu,hwv]⟩
    have hne : ¬F.Adj t w := by simp [F,deleteEdges_adj,Sym2.eq_iff]
    have hne' : ¬F.Adj v u := fun h => (show ¬ T.Adj v u by
      simp [T,deleteEdges_adj,Sym2.eq_iff]) (hfT h)
    have hf := filled_forest m hz (hfG.trans hG) ht
    have h₁ := hf.close (hG hw.symm) hf.unit rfl rfl rfl rfl (fill_close m z hwt)
    have hg₁ := hf.gap reg (hG hw.symm) hne
    have hfix (a b : Site V N) (ha : G.Reachable u a) :
        (fill m z T)⁻¹ a b = (fill m z F)⁻¹ a b := by
      have hzero (x : Site V N) (hx : G.Reachable x w) : (fill m z F)⁻¹ a x = 0 := by
        apply forest_zero m hf.unit hf.action
        intro h
        exact hsep ((ha.trans (h.symm.some.mapLe hfG).reachable).trans hx)
      rw [h₁.inverse hg₁.1,hzero w .rfl,hzero t hw.symm.reachable]
      simp
    have h₂ := hf.close (hG hu.symm) (h₁.isUnit hg₁.1) (hfix u u .rfl)
      (hfix v v hu.reachable) (hfix u v .rfl) (hfix v u hu.reachable) (fill_close m z hu)
    have hg₂ := hf.gap reg (hG hu.symm) hne'
    obtain ⟨p,hp⟩ := base F hfG ht (dist_delete_le (dist_delete_le hd u v) w t)
    let q := p.attach h₁ hg₁.1 hg₁.2 hn hC
    have hq : Decays T q.W (growth (L/β) K β) β :=
      hp.close p.nonneg hl₀ hk hβ reg.bl.le hfT hwt
    exact ⟨q.attach h₂ hg₂.1 hg₂.2 hn hc',hq.close q.nonneg hl₁ hk hβ reg.bl.le htG hu⟩

end RandomLift.Local


