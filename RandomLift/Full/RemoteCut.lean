import RandomLift.Full.CollarReturn

/-!
# A finite remote cut and the return comparison

The cut need not be a single edge. All changed incidences must have
their endpoints in the specified remote set. The cost exhibits two
factors of exponential decay.
-/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace RandomLift.Local
variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω τ : Lift H N} {m : Physical H} {z : ℂ}
    {G T : SimpleGraph (Site V N)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    {x y : Site V N} {q : Weight V}
    {R ℓ : ℕ} {c L M C β K B : ℝ}

theorem Realm.exponential (b : Realm τ G R)
    (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hβ : 0 < β)
    (hs : perturbation ω m z R * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    IsUnit (frozen G (Qedge ω z) z) ∧
    ∀ i j n, (G.Reachable i j → n ≤ G.dist i j) →
      ‖(frozen G (Qedge ω z) z)⁻¹ i j‖ ≤ 2 * propagation L K β * β^n := by
  have hsmall : directed ω m z * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2 := by
    have h : directed ω m z ≤ perturbation ω m z R :=
      le_add_of_nonneg_right (mul_nonneg (starting_pos R).le (max₀_nonneg _ _))
    have hl := reg.Ln
    have hk := reg.Kn
    have hc := reg.Cn
    have hm : 0 ≤ pathMass L M K := by
      apply le_max_of_le_left
      unfold pathBound edgeBound
      positivity
    exact le_trans (mul_le_mul_of_nonneg_right h
      (by unfold pathLength pathCut edgeLength edgeCut startingLength; positivity)) hs
  have hn := b.holes_nonneg
  obtain ⟨p,hdec⟩ := decay_frame hz reg b.sub hn (fun _ => le_rfl) hβ b.diameter b.cycles
  have hr : 0 ≤ directed ω m z := max₀_nonneg _ _
  have hL := reg.Ln
  have hK := reg.Kn
  have hC := reg.Cn
  have hM := reg.Mn
  have hd : 0 ≤ Local.propagation L K β := by unfold Local.propagation growth; positivity
  have hm₀ : 0 ≤ pathMass L M K := by
    apply le_max_of_le_left
    unfold pathBound edgeBound
    positivity
  have hrow (a : Site V N) : ∑ u, holes H G u * (p.W a u)^2 ≤ pathMass L M K/4 := by
    refine (p.rows a).trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact le_max_right _ _
  have hc : Tree.CutEnvelope p.W (pathCut C K) (pathLength R) := by
    intro i j
    obtain ⟨t,ht,hp⟩ := p.cuts i j
    refine ⟨t,ht.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)),?_⟩
    intro u hu
    obtain ⟨a,ha,hm⟩ := hp u hu
    exact ⟨a,ha,hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) (p.nonneg i j))
      (sq_nonneg _))⟩
  have hconv := hc.convolution p.nonneg hn (by unfold pathCut edgeCut; positivity)
    (show 0 ≤ pathMass L M K/4 by positivity) hrow
  let B := fill m z G - diagonal (complement G (Qedge ω z-m.edge z))
  have hb : IsUnit B ∧ ∀ i j, ‖B⁻¹ i j‖ ≤ 2*p.W i j := by
    apply Tree.perturbSparse (fill_unit m hz b.sub) p.major
    intro i j
    calc
      _ ≤ directed ω m z * ∑ u, holes H G u * p.W i u * p.W u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (complement_bound b.sub m ω z u) (p.nonneg i u)) (p.nonneg u j)).trans_eq (by unfold holes; ring)
      _ ≤ directed ω m z * (pathLength R * pathCut C K * (pathMass L M K/4) * p.W i j) :=
        mul_le_mul_of_nonneg_left (hconv i j) hr
      _ ≤ _ := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hsmall (p.nonneg i j)).trans_eq (by ring)

  rw [frozen_change hz m G]
  refine ⟨hb.1,fun i j n h => ?_⟩
  rw [mul_assoc]
  exact (hb.2 i j).trans (mul_le_mul_of_nonneg_left
    (hdec.remote hd hβ.le reg.bl.le h) (by norm_num))

/-- Only incidences with both endpoints in S were removed. -/
structure Remote (G T : SimpleGraph (Site V N)) (x y : Site V N)
    (S : Finset (Site V N)) (ℓ : ℕ) : Prop where
  sub : T ≤ G
  endpoints : ∀ i j, G.Adj i j → ¬ T.Adj i j → i ∈ S ∧ j ∈ S
  left : ∀ i ∈ S, G.Reachable x i → ℓ ≤ G.dist x i
  right : ∀ i ∈ S, G.Reachable i y → ℓ ≤ G.dist i y

variable {S : Finset (Site V N)}

theorem Remote.support (a : Remote G T x y S ℓ) (q : Weight V) (z : ℂ) (i j : Site V N)
    (h : (frozen T q z - frozen G q z) i j ≠ 0) : i ∈ S ∧ j ∈ S := by
  by_cases he : i=j
  · subst j
    by_contra hn
    have hni : i ∉ S := fun hi => hn ⟨hi,hi⟩
    have hnbr : T.neighborFinset i = G.neighborFinset i := by
      ext v
      rw [mem_neighborFinset,mem_neighborFinset]
      exact ⟨fun ht => a.sub ht,fun hg =>
        Classical.byContradiction fun ht => hni (a.endpoints i v hg ht).1⟩
    simp [frozen,adjMatrix_apply,complement,hnbr] at h
  by_cases hg : G.Adj i j
  · by_cases ht : T.Adj i j
    · simp [frozen,adjMatrix_apply,diagonal_apply,he,hg,ht] at h
    · exact a.endpoints i j hg ht
  have ht : ¬T.Adj i j := fun h => hg (a.sub h)
  simp [frozen,adjMatrix_apply,diagonal_apply,he,hg,ht] at h

theorem Remote.change (a : Remote G T x y S ℓ) (g : Realm τ G R)
    (hB : 0 ≤ B) (hq : ∀ i j, H.Adj i j → ‖q i j‖ ≤ B) (z : ℂ) (i j : Site V N) :
    ‖(frozen T q z - frozen G q z) i j‖ ≤ 1 + (H.maxDegree:ℝ) * B := by
  by_cases he : i=j
  · subst j
    have hs : T.neighborFinset i ⊆ G.neighborFinset i := fun u hu =>
      (G.mem_neighborFinset _ _).mpr (a.sub ((T.mem_neighborFinset _ _).mp hu))
    have hdiff : (frozen T q z - frozen G q z) i i =
        -(∑ v ∈ G.neighborFinset i \ T.neighborFinset i, q i.1 v.1) := by
      simp only [frozen,Matrix.sub_apply,adjMatrix_apply,diagonal_apply,if_true,complement,
        sum_sdiff_eq_sub hs, G.loopless i,T.loopless i,if_false]
      ring
    rw [hdiff,norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have hle := sum_le_sum (s := G.neighborFinset i \ T.neighborFinset i)
      (fun v hv => hq _ _ (g.sub ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1)).1)
    rw [sum_const,nsmul_eq_mul] at hle
    have hG : (G.degree i:ℝ) ≤ H.degree i.1 := sub_nonneg.mp (g.holes_nonneg i)
    have hd : ((G.neighborFinset i \ T.neighborFinset i).card:ℝ) ≤ G.degree i := by
      rw [← card_neighborFinset_eq_degree]
      exact Nat.cast_le.mpr (card_le_card sdiff_subset)
    exact hle.trans ((mul_le_mul_of_nonneg_right
      (hd.trans (hG.trans (Nat.cast_le.mpr (H.degree_le_maxDegree _)))) hB).trans
        (le_add_of_nonneg_left zero_le_one))
  · have ht : 1 ≤ 1 + (H.maxDegree:ℝ)*B := le_add_of_nonneg_right (by positivity)
    refine le_trans ?_ ht
    simp only [frozen,Matrix.sub_apply,diagonal_apply,if_neg he,adjMatrix_apply]
    split_ifs <;> simp

def remoteCost (n d ℓ : ℕ) (B L K β : ℝ) :=
  (n:ℝ)^2 * (1 + (d:ℝ)*B) * (2 * propagation L K β * β^ℓ)^2

theorem Remote.compare (a : Remote G T x y S ℓ)
    (g : Realm τ G R) (t : Realm τ T R)
    (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hβ : 0 < β)
    (hB : 0 ≤ B) (hq : ∀ i j, H.Adj i j → ‖Qedge ω z i j‖ ≤ B)
    (hs : perturbation ω m z R * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    ‖(frozen G (Qedge ω z) z)⁻¹ x y - (frozen T (Qedge ω z) z)⁻¹ x y‖ ≤
      remoteCost S.card H.maxDegree ℓ B L K β := by
  obtain ⟨hu,hx⟩ := g.exponential hz reg hβ hs
  obtain ⟨hv,hy⟩ := t.exponential hz reg hβ hs
  refine Tree.cut x y S hu hv (a.support _ _) (fun i _ j _ => a.change g hB hq _ i j)
    (fun i hi => hx x i ℓ (a.left i hi)) (fun i hi => hy i y ℓ ?_)
  intro h
  obtain ⟨p,hp,he⟩ := h.exists_path_of_dist
  exact (a.right i hi (p.mapLe a.sub).reachable).trans
    ((G.dist_le (p.mapLe a.sub)).trans_eq (by simpa using he))

end RandomLift.Local


namespace RandomLift.Green.Sites
open Local Sampling

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω τ : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Site V N} {m : Physical H}
    {G T : SimpleGraph (Site V N)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    {R k : ℕ} {S : Finset (Site V N)}
    {c L M C β K B : ℝ} (P : Sites κ ν ω s r x y)

omit [DecidableEq α] in
/-- B.compare including the remote deletion needed when the local window
does not contain the full cycle of the ambient graph. -/
theorem frozen_cut_return [NeZero N] (g : Realm τ G R) (t : Realm τ T R)
    (a : Remote G T x y S k)
    (chart : Trim G P.inside (Set.range P.core))
    (window : Trim T (restricted τ k x y) (patch τ k x y))
    (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hβ : 0 < β)
    (hB : 0 ≤ B) (hq : ∀ i j, H.Adj i j → ‖Qedge ω z i j‖ ≤ B)
    (had : ∀ i j, H.Adj i j → Qedge ω z i j ≠ 0)
    (hs : perturbation ω m z R * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    ‖localEntry τ k x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤
      2 * (residue ω z * pathTotal R L M K) + remoteCost S.card H.maxDegree k B L K β := by
  have hx : x ∈ Set.range P.core := ⟨P.u,P.start⟩
  have hy : y ∈ Set.range P.core := ⟨P.t,P.finish⟩
  obtain ⟨hu,hc⟩ := chart.compare g hx hy hz reg had hs
  obtain ⟨hw,he⟩ := window.compare t (left_mem_pairBall ..) (right_mem_pairBall ..) hz reg had hs
  have hremote := a.compare g t hz reg hβ hB hq hs
  rw [P.frozen_inverse hz hu,← frozen_local τ k x y hz (Qedge ω z)
    (fun _ _ h => Qedge_of_nonedge ω z h) hw,two_mul,add_right_comm]
  rw [norm_sub_rev] at he hremote
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hremote)) hc)

end RandomLift.Green.Sites

