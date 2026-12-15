import RandomLift.Full.Interior
import RandomLift.Full.Paths

/-!
# Exact removal of singly attached forests at a frozen weight

A diagonal residual on the exterior vertices restores the exact cavity
recursion for a possibly non-physical weight. The modified inverse on the
core then agrees exactly with the frozen core inverse.
-/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace RandomLift.Local

variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω τ : Lift H N} {m : Physical H} {z : ℂ}
    {G T : SimpleGraph (Site V N)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    {S : Set (Site V N)} {x y : Site V N} {q : Weight V}

def complement (G : SimpleGraph (Site V N)) [DecidableRel G.Adj] (q : Weight V)
    (i : Site V N) :=
  (∑ j, q i.1 j) - ∑ j ∈ G.neighborFinset i, q i.1 j.1

def frozen (G : SimpleGraph (Site V N)) [DecidableRel G.Adj] (q : Weight V) (z : ℂ) :=
  G.adjMatrix ℂ - diagonal (fun i => z + complement G q i)

theorem frozen_action (G : SimpleGraph (Site V N)) [DecidableRel G.Adj]
    (q : Weight V) (z : ℂ) (v : Site V N → ℂ) (i : Site V N) :
    (frozen G q z *ᵥ v) i =
      (∑ j ∈ G.neighborFinset i, (v j + q i.1 j.1 * v i)) - (z + ∑ b, q i.1 b)*v i := by
  rw [frozen, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    adjMatrix_mulVec_apply, complement, sum_add_distrib, ← sum_mul]
  ring

/-- A finite orientation of all noncore edges toward the core. The rank
strictly increases toward the core. Isolated padded vertices need no edge. -/
structure Trim (G T : SimpleGraph (Site V N)) (S : Set (Site V N)) where
  parent : Site V N → Site V N
  rank : Site V N → ℕ
  inner : ∀ i j, T.Adj i j ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j
  attached : ∀ i j, i ∉ S → G.Adj i j → G.Adj i (parent i)
  toward : ∀ i j, i ∉ S → G.Adj i j → j ≠ parent i →
    j ∉ S ∧ parent j = i ∧ rank j < rank i

namespace Trim
variable (b : Trim G T S)

def loss (q : Weight V) (z : ℂ) (i : Site V N) :=
  if i ∉ S ∧ G.Adj i (b.parent i) then
    Algebra.residual (q (b.parent i).1 i.1) z (outgoingExcept q (b.parent i).1 i.1)
  else 0

def corrected (q : Weight V) (z : ℂ) := frozen G q z - diagonal (b.loss q z)

omit [DecidableRel T.Adj] in
theorem branch_row (q : Weight V) (z : ℂ) (hy : y ∈ S) (v : Site V N → ℂ)
    (hv : ∀ i, (b.corrected q z *ᵥ v) i = if i=y then 1 else 0)
    (hne : ∀ i, i ∉ S → G.Adj i (b.parent i) → q (b.parent i).1 i.1 ≠ 0)
    (i : Site V N) (hi : i ∉ S) (hu : G.Adj i (b.parent i)) :
    v i + q (b.parent i).1 i.1 * v (b.parent i) = 0 := by
  induction i using (measure b.rank).wf.induction with
  | h i ih =>
    have he (j : Site V N) (hj : j ∈ G.neighborFinset i) (hne' : j ≠ b.parent i) :
        v j + q i.1 j.1 * v i = 0 := by
      obtain ⟨ha,hp,hr⟩ := b.toward i j hi ((G.mem_neighborFinset _ _).mp hj) hne'
      have ht := ih j hr ha (by rw [hp]; exact ((G.mem_neighborFinset _ _).mp hj).symm)
      rwa [hp] at ht
    have h := hv i
    rw [corrected,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,
      frozen_action,Finset.sum_eq_single_of_mem (b.parent i)
        ((G.mem_neighborFinset _ _).mpr hu) he,loss,if_pos ⟨hi,hu⟩,
      if_neg (show i ≠ y from fun h => hi (h.symm ▸ hy))] at h
    rw [← Finset.sum_erase_add _ _ (mem_univ (b.parent i).1),Algebra.residual,
      outgoingExcept] at h
    have hn := hne i hi hu
    rw [neg_div] at h
    have hc : q (b.parent i).1 i.1 * (1 / q (b.parent i).1 i.1) = 1 :=
      mul_one_div_cancel hn
    linear_combination q (b.parent i).1 i.1 * h - v i * hc

theorem restrict_column (q : Weight V) (z : ℂ) (hy : y ∈ S)
    (hu : IsUnit (b.corrected q z))
    (hne : ∀ i, i ∉ S → G.Adj i (b.parent i) → q (b.parent i).1 i.1 ≠ 0) :
    let v := fun j => if j ∈ S then (b.corrected q z)⁻¹ j y else 0
    frozen T q z *ᵥ v = fun i => (1 : Matrix (Site V N) (Site V N) ℂ) i y := by
  let F := b.corrected q z
  let v := fun j => F⁻¹ j y
  let w := fun j => if j ∈ S then v j else 0
  have hv (i) : (F *ᵥ v) i = if i=y then 1 else 0 := by
    change (F * F⁻¹) i y = _
    rw [F.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_apply]
  change frozen T q z *ᵥ w = _
  funext i
  rw [frozen_action, Matrix.one_apply]
  by_cases hi : i ∈ S
  · have hs : ∑ j ∈ T.neighborFinset i, (w j + q i.1 j.1 * w i) =
        ∑ j ∈ G.neighborFinset i, (v j + q i.1 j.1 * v i) := by
      calc
        _ = ∑ j ∈ T.neighborFinset i, (v j + q i.1 j.1 * v i) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have ht := ((b.inner i j).mp ((T.mem_neighborFinset _ _).mp hj)).2.1
          simp [w,hi,ht]
        _ = _ := by
          apply Finset.sum_subset
          · intro j hj
            exact (G.mem_neighborFinset _ _).mpr
              ((b.inner i j).mp ((T.mem_neighborFinset _ _).mp hj)).2.2
          intro j hj ht
          have hg := (G.mem_neighborFinset _ _).mp hj
          have ha : j ∉ S := fun h =>
            ht ((T.mem_neighborFinset _ _).mpr ((b.inner i j).mpr ⟨hi,h,hg⟩))
          have hp : i = b.parent j := by
            by_contra hn
            exact (b.toward j i ha hg.symm hn).1 hi
          have hr := b.branch_row q z hy v hv hne j ha (hp ▸ hg.symm)
          rwa [← hp] at hr
    rw [hs,show w i = v i from if_pos hi, ← frozen_action]
    have hh := hv i
    rw [show F = b.corrected q z from rfl,corrected, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal, loss, if_neg (fun h => h.1 hi),zero_mul,sub_zero] at hh
    exact hh
  · have he : T.neighborFinset i = ∅ := by ext j; simp [b.inner,hi]
    simp [he,w,hi,show i ≠ y from fun h => hi (h.symm ▸ hy)]

theorem restrict_entry (q : Weight V) (z : ℂ) (hx : x ∈ S) (hy : y ∈ S)
    (hu : IsUnit (b.corrected q z)) (ht : IsUnit (frozen T q z))
    (hne : ∀ i, i ∉ S → G.Adj i (b.parent i) → q (b.parent i).1 i.1 ≠ 0) :
    (b.corrected q z)⁻¹ x y = (frozen T q z)⁻¹ x y := by
  have h := congrArg (fun v => (frozen T q z)⁻¹ *ᵥ v) (b.restrict_column q z hy hu hne)
  dsimp only at h
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp ht), Matrix.one_mulVec] at h
  have h' := congrFun h x
  change (if x ∈ S then _ else _) = ((frozen T q z)⁻¹ * (1 : Matrix (Site V N) (Site V N) ℂ)) x y at h'
  rwa [if_pos hx, mul_one] at h'

end Trim


/-- The corrected inverse restricted to the core is a right inverse on
all core columns. The other columns have a nonzero scalar diagonal. -/
theorem Trim.unit (b : Trim G T S) (q : Weight V) (z : ℂ)
    (hu : IsUnit (b.corrected q z))
    (hne : ∀ i, i ∉ S → G.Adj i (b.parent i) → q (b.parent i).1 i.1 ≠ 0)
    (ho : ∀ i, z + ∑ a, q i a ≠ 0) :
    IsUnit (frozen T q z) := by
  let B : Matrix (Site V N) (Site V N) ℂ := Matrix.of fun i j =>
    if j ∈ S then (if i ∈ S then (b.corrected q z)⁻¹ i j else 0)
      else if i=j then -1 / (z + ∑ a, q j.1 a) else 0
  have hb : frozen T q z * B = 1 := by
    ext i j
    change (frozen T q z *ᵥ (fun k => B k j)) i = _
    by_cases hj : j ∈ S
    · simp only [B,Matrix.of_apply,if_pos hj]
      exact congrFun (b.restrict_column q z hj hu hne) i
    · rw [frozen_action]
      by_cases h : i=j
      · subst i
        have he : T.neighborFinset j = ∅ := by ext a; simp [b.inner,hj]
        simp only [he,sum_empty,zero_sub,B,Matrix.of_apply,if_neg hj,if_pos rfl,Matrix.one_apply_eq]
        field_simp [ho]
      · have hzero (k : Site V N) (hk : k ≠ j) : B k j = 0 := by simp [B,hj,hk]
        rw [show B i j = 0 from hzero i h,mul_zero,sub_zero,Matrix.one_apply_ne h]
        refine sum_eq_zero fun k hk => ?_
        have hmem := ((b.inner i k).mp ((T.mem_neighborFinset _ _).mp hk)).2.1
        rw [hzero k (fun he => hj (he ▸ hmem)),mul_zero,add_zero]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hb)

omit [DecidableRel H.Adj] in
theorem frozen_change (hz : 0 < z.im) (m : Physical H) (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] (q : Weight V) :
    frozen G q z = fill m z G - diagonal (complement G (q-m.edge z)) := by
  rw [frozen,fill,sub_sub,diagonal_add]
  congr 2
  funext i
  simp only [complement,Pi.sub_apply,sum_sub_distrib,m.vdyson z hz]
  ring_nf

/-- Variation is charged only at absent neighbor types. -/
theorem complement_bound (hG : G ≤ liftGraph τ) (m : Physical H) (ω : Lift H N)
    (z : ℂ) (i : Site V N) :
    ‖complement G (Qedge ω z - m.edge z) i‖ ≤
      ((H.degree i.1:ℝ) - G.degree i) * directed ω m z := by
  let q := Qedge ω z - m.edge z
  let U := (G.neighborFinset i).image Prod.fst
  have hin : Set.InjOn Prod.fst (G.neighborFinset i : Set (Site V N)) := by
    intro a ha b hb he
    have ha' := hG ((G.mem_neighborFinset i a).mp ha)
    have hb' := hG ((G.mem_neighborFinset i b).mp hb)
    exact Prod.ext he (by rw [← ha'.2, ← hb'.2, he])
  have hs : U ⊆ H.neighborFinset i.1 := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact (H.mem_neighborFinset i.1 _).mpr (hG ((G.mem_neighborFinset i w).mp hw)).1
  have he : complement G q i = ∑ j ∈ H.neighborFinset i.1 \ U, q i.1 j := by
    have hl : ∑ j, q i.1 j = ∑ j ∈ H.neighborFinset i.1, q i.1 j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hn : ¬ H.Adj i.1 j := fun h => hj ((H.mem_neighborFinset _ _).mpr h)
      simp [q,Qedge_of_nonedge ω z hn,m.off _ _ _ hn]
    rw [complement,hl,sum_sdiff_eq_sub hs,show U = (G.neighborFinset i).image Prod.fst from rfl,sum_image hin]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_le_sum (s := H.neighborFinset i.1 \ U)
    (fun j _ => directed_bound ω m z i.1 j)
  rw [sum_const,nsmul_eq_mul,card_sdiff hs,Nat.cast_sub (card_le_card hs),
    card_neighborFinset_eq_degree,show U.card = G.degree i from
      (card_image_of_injOn hin).trans (card_neighborFinset_eq_degree _ _)] at h
  exact h

omit [DecidableRel T.Adj] in
theorem Trim.loss_bound (b : Trim G T S) (hG : G ≤ liftGraph τ)
    (ω : Lift H N) (z : ℂ) (i : Site V N) : ‖b.loss (Qedge ω z) z i‖ ≤ residue ω z := by
  unfold loss
  split
  · rename_i h
    exact residue_bound ω z (hG h.2.symm).1
  · rw [norm_zero]
    exact max₀_nonneg _ _


variable {R : ℕ} {c L M C β K : ℝ}

structure Realm (τ : Lift H N) (G : SimpleGraph (Site V N)) (R : ℕ) : Prop where
  sub : G ≤ liftGraph τ
  diameter : ∀ i j, G.dist i j ≤ 4*R+1
  cycles : G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w t, G.Adj u v ∧ G.Adj w t ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,t)}).IsAcyclic)

def holes (H : SimpleGraph V) [DecidableRel H.Adj] (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] (i : Site V N) := (H.degree i.1:ℝ) - G.degree i

def load (H : SimpleGraph V) [DecidableRel H.Adj] (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] (R : ℕ) (i : Site V N) :=
  holes H G i + (startingLength R)⁻¹

abbrev RealmFrame (m : Physical H) (z : ℂ) (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] (R : ℕ) (L M C K : ℝ) :=
  Tree.Frame (fill m z G) (load H G R)
    (pathBound L K) (edgeMass (edgeBound L K) (edgeMass L (M+L^2) K) K)
    (edgeCut (edgeCut C K) K) (edgeLength (edgeLength (startingLength R)))

namespace Realm
variable (h : Realm τ G R)
include h

theorem holes_nonneg (i : Site V N) : 0 ≤ holes H G i := by
  apply sub_nonneg.mpr
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn Prod.fst
  · exact fun u hu => (H.mem_neighborFinset _ _).mpr
      (h.sub ((G.mem_neighborFinset _ _).mp hu)).1
  · intro u hu v hv he
    have huo := h.sub ((G.mem_neighborFinset _ _).mp hu)
    have hvo := h.sub ((G.mem_neighborFinset _ _).mp hv)
    exact Prod.ext he (by rw [← huo.2, ← hvo.2, he])

theorem load_nonneg (i : Site V N) : 0 ≤ load H G R i :=
  add_nonneg (h.holes_nonneg i) (inv_nonneg.mpr (starting_pos _).le)

theorem exists_frame (hz : 0 < z.im) (reg : Constants m z c L M C β K) :
    Nonempty (RealmFrame m z G R L M C K) := by
  refine assemble hz reg h.sub h.load_nonneg ?_ h.diameter h.cycles
  intro F inst hF ht hd
  have hsub := hF.trans h.sub
  have f := filled_forest m hz hsub ht
  have hdiam (i j : Site V N) : (F.dist i j : ℝ) + 1 ≤ startingLength R :=
    add_le_add (Nat.cast_le.mpr (hd i j)) le_rfl
  have ha : (F.adjMatrix ℂ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [adjMatrix_apply, F.adj_comm]
    split <;> simp
  let d := fun i => -1 / m.vertex z i.1 - ∑ j ∈ F.neighborFinset i, m.edge z i.1 j.1
  have hb (i : Site V N) : c*holes H G i ≤ (d i).im := by
    refine le_trans ?_ (fill_lower m hz hsub reg.edge i)
    apply mul_le_mul_of_nonneg_left _ reg.cpos.le
    apply sub_le_sub_left
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    exact (G.mem_neighborFinset _ _).mpr (hF ((F.mem_neighborFinset _ _).mp hj))
  let p := f.frame reg hdiam (mass := holes H G) (Adj := F.adjMatrix ℂ) (d := d) rfl ha hb
  refine ⟨p.W,p.major,p.symm,p.bounded,?_,p.cuts⟩
  intro i
  simp only [load, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add (p.rows i)
  have ht : ∑ j, p.W i j ^ 2 ≤ startingLength R * L^2 := f.total reg hd i
  exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (starting_pos R).le)).trans_eq
    (inv_mul_cancel_left₀ (starting_pos R).ne' _)

theorem perturbed (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (p : RealmFrame m z G R L M C K) {a : ℝ} (ha : 0 ≤ a)
    (hs : a * (pathLength R * pathCut C K * (pathMass L M K / 4)) ≤ 1/2)
    {B : Matrix (Site V N) (Site V N) ℂ} {d : Site V N → ℂ}
    (he : B = fill m z G - diagonal d) (hd : ∀ u, ‖d u‖ ≤ load H G R u * a) :
    IsUnit B ∧
      (∀ i, ∑ u, ‖B⁻¹ i u‖^2 ≤ pathTotal R L M K) ∧
      (∀ j, ∑ u, ‖B⁻¹ u j‖^2 ≤ pathTotal R L M K) := by
  have hm := reg.Mn
  have hl := reg.Ln
  have hk := reg.Kn
  have hc := reg.Cn
  have hM : 0 ≤ pathMass L M K := by
    apply le_max_of_le_left
    unfold pathBound edgeBound
    positivity
  have hrow (i : Site V N) : ∑ u, load H G R u * (p.W i u)^2 ≤ pathMass L M K/4 := by
    refine (p.rows i).trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact le_max_right _ _
  have hcut : Tree.CutEnvelope p.W (pathCut C K) (pathLength R) := by
    intro i j
    obtain ⟨s,hs',h'⟩ := p.cuts i j
    refine ⟨s,hs'.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)),?_⟩
    intro u hu
    obtain ⟨a,ha',hm'⟩ := h' u hu
    exact ⟨a,ha',hm'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (p.nonneg i j))
      (sq_nonneg _))⟩
  have conv := hcut.convolution p.nonneg h.load_nonneg (by unfold pathCut edgeCut; positivity)
    (show 0 ≤ pathMass L M K/4 by positivity) hrow
  have hb : IsUnit B ∧ ∀ i j, ‖B⁻¹ i j‖ ≤ 2 * p.W i j := by
    rw [he]
    apply Tree.perturbSparse (fill_unit m hz h.sub) p.major
    intro i j
    calc
      _ ≤ a * ∑ u, load H G R u * p.W i u * p.W u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hd u) (p.nonneg i u)) (p.nonneg u j)).trans_eq (by ring)
      _ ≤ a * (pathLength R * pathCut C K * (pathMass L M K/4) * p.W i j) :=
        mul_le_mul_of_nonneg_left (conv i j) ha
      _ ≤ _ := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hs (p.nonneg i j)).trans_eq (by ring)
  have hsum (i : Site V N) : ∑ u, ‖B⁻¹ i u‖^2 ≤ pathTotal R L M K := by
    have hpos := starting_pos R
    have ht : (startingLength R)⁻¹ * (∑ u, ‖B⁻¹ i u‖^2) ≤ pathMass L M K := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun u _ => ?_)
        ((Tree.squareMass h.load_nonneg hb.2 i).trans
          ((mul_le_mul_of_nonneg_left (hrow i) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)))
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (h.holes_nonneg u)) (sq_nonneg _)
    exact (inv_mul_le_iff₀ hpos).mp ht
  have hsym : B⁻¹.IsSymm := by
    rw [Matrix.IsSymm, transpose_nonsing_inv, he, transpose_sub,(fill_symm m z G).eq,
      diagonal_transpose]
  exact ⟨hb.1,hsum,fun j => le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [hsym.apply j i])) (hsum j)⟩

end Realm


def perturbation (ω : Lift H N) (m : Physical H) (z : ℂ) (R : ℕ) :=
  directed ω m z + startingLength R * residue ω z

theorem Trim.compare [NeZero N] (b : Trim G T S) (h : Realm τ G R)
    (hx : x ∈ S) (hy : y ∈ S)
    (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (had : ∀ i j, H.Adj i j → Qedge ω z i j ≠ 0)
    (hs : perturbation ω m z R * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    IsUnit (frozen T (Qedge ω z) z) ∧
      ‖(frozen G (Qedge ω z) z)⁻¹ x y - (frozen T (Qedge ω z) z)⁻¹ x y‖ ≤
        residue ω z * pathTotal R L M K := by
  obtain ⟨p⟩ := h.exists_frame hz reg
  have hd : 0 ≤ directed ω m z := max₀_nonneg _ _
  have hr : 0 ≤ residue ω z := max₀_nonneg _ _
  have hl := starting_pos R
  have hpert : 0 ≤ perturbation ω m z R := add_nonneg hd (mul_nonneg hl.le hr)
  let q := Qedge ω z
  let d := complement G (q-m.edge z)
  let e := b.loss q z
  have hdiag (i : Site V N) :
      ‖d i‖ + residue ω z ≤ load H G R i * perturbation ω m z R := by
    have h₁ : ‖d i‖ ≤ holes H G i * directed ω m z :=
      complement_bound h.sub m ω z i
    unfold load perturbation
    rw [add_mul, inv_mul_eq_div, add_div, mul_div_cancel_left₀ _ hl.ne']
    linarith only [h₁,div_nonneg hd hl.le,mul_nonneg (h.holes_nonneg i) (mul_nonneg hl.le hr)]
  have hA := h.perturbed hz reg p hpert hs (frozen_change hz m G q)
    (fun i => (le_add_of_nonneg_right hr).trans (hdiag i))
  have he : b.corrected q z = fill m z G - diagonal (d+e) := by
    rw [corrected,frozen_change hz m G q,sub_sub,diagonal_add]
    rfl
  have hB := h.perturbed hz reg p hpert hs he (fun i =>
    (norm_add_le (d i) (e i)).trans ((add_le_add le_rfl (b.loss_bound h.sub ω z i)).trans
      (hdiag i)))
  have hne (i : Site V N) (_ : i ∉ S) (hi : G.Adj i (b.parent i)) :
      q (b.parent i).1 i.1 ≠ 0 := had _ _ (h.sub hi.symm).1
  have hT := b.unit q z hB.1 hne (fun i => by
    rw [show q = Qedge ω z from rfl,← empirical_reconstruction ω hz i]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (Qvertex_ne_zero ω hz i))
  refine ⟨hT,?_⟩
  rw [← b.restrict_entry q z hx hy hB.1 hT hne]
  have hdiff : b.corrected q z - frozen G q z = diagonal (-e) := by
    simp [corrected, e,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  have hh := Tree.zchange (b := fun _ => (1:ℝ)) (C := pathTotal R L M K)
    (D := pathTotal R L M K) x y hA.1 hB.1 hdiff (fun _ => zero_le_one) hr
    (le_refl (0:ℝ)) (fun i => by
      rw [Pi.neg_apply,norm_neg,one_mul,add_zero]
      exact b.loss_bound h.sub ω z i)
    (by simpa using hA.2.1 x) (by simpa using hB.2.2 y) (hA.2.1 x) (hB.2.2 y)
  simpa using hh

/-- Replace the normalized off-patch diagonal by the prescribed padding.
The entry on the two centres is unchanged. -/
theorem frozen_local (τ : Lift H N) (r : ℕ) (x y : Site V N)
    (hz : 0 < z.im) (q : Weight V) (hoff : ∀ i j, ¬H.Adj i j → q i j = 0)
    (hu : IsUnit (frozen (restricted τ r x y) q z)) :
    (frozen (restricted τ r x y) q z)⁻¹ x y = localEntry τ r x y z q := by
  let G := restricted τ r x y
  let F := frozen G q z
  let E := ext τ r x y z q
  have hy : y ∈ patch τ r x y := right_mem_pairBall ..
  have hx : x ∈ patch τ r x y := left_mem_pairBall ..
  have ha : cutMatrix τ r x y = G.adjMatrix ℂ := by
    ext u v
    simp [cutMatrix,G,adjacency,adjMatrix_apply,restricted_adj,ite_and]
  have hc (i : Site V N) (hi : i ∈ patch τ r x y) :
      complement G q i = ∑ e ∈ slots τ r x y i, Function.uncurry q e := by
    have hrow := extension_row τ r x y z q (fun _ => 1) i
    rw [if_pos hi] at hrow
    have hsingle (v : Site V N → ℂ) :
        (∑ j ∈ G.neighborFinset i, v j) = ∑ a ∈ H.neighborFinset i.1,
          if (a,edgePerm τ i.1 a i.2) ∈ patch τ r x y then v (a,edgePerm τ i.1 a i.2) else 0 := by
      rw [neighborFinset_eq_filter, sum_filter,Fintype.sum_prod_type,
        neighborFinset_eq_filter,sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : H.Adj i.1 j
      · rw [if_pos h,Finset.sum_eq_single (edgePerm τ i.1 j i.2)]
        · simp [G,restricted_adj,hi,liftGraph_adj,h]
        · intro b _ hb
          simp [G,restricted_adj,hi,liftGraph_adj,h,Ne.symm hb]
        · simp
      · simp [G,restricted_adj,liftGraph_adj,h]
    have hall : ∑ j, q i.1 j = ∑ j ∈ H.neighborFinset i.1, q i.1 j := by
      symm
      apply sum_subset (subset_univ _)
      exact fun j _ hj => hoff _ _ fun h => hj ((H.mem_neighborFinset _ _).mpr h)
    rw [ext,Tree.extension,ha,Matrix.sub_mulVec,Pi.sub_apply,
      adjMatrix_mulVec_apply,Matrix.mulVec_diagonal,hsingle] at hrow
    rw [complement,hall,hsingle]
    have h := Finset.sum_congr (s₁ := H.neighborFinset i.1) (s₂ := H.neighborFinset i.1)
      (f := fun a => q i.1 a - (if (a,edgePerm τ i.1 a i.2) ∈ patch τ r x y then q i.1 a else 0))
      (g := fun a => (if (a,edgePerm τ i.1 a i.2) ∈ patch τ r x y then (1:ℂ) else 0)
        - (if (a,edgePerm τ i.1 a i.2) ∈ patch τ r x y then (1:ℂ) else -q i.1 a * 1))
      rfl (by intro j _; dsimp only; split <;> ring)
    rw [sum_sub_distrib,sum_sub_distrib] at h
    linear_combination h + hrow
  have hi (i : Site V N) (v : Site V N → ℂ) (h : i ∈ patch τ r x y) :
      (E *ᵥ v) i = (F *ᵥ v) i := by
    simp only [E,F,ext,Tree.extension,ha,frozen,Matrix.sub_mulVec,Pi.sub_apply,
      Matrix.mulVec_diagonal,hc i h]
  have ho (i : Site V N) (v : Site V N → ℂ) (h : i ∉ patch τ r x y) :
      (E *ᵥ v) i = -z*v i := by
    have h' := extension_row τ r x y z q v i
    rw [if_neg h] at h'
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left h'
  have he : IsUnit E := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hv
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    funext i
    change (F *ᵥ v) i = (F *ᵥ w) i
    by_cases h : i ∈ patch τ r x y
    · rw [← hi i v h,← hi i w h,hv]
    · have hne : -z ≠ 0 := neg_ne_zero.mpr fun heq => by simp [heq] at hz
      have hw : v i = w i := mul_left_cancel₀ hne (by rw [← ho i v h,← ho i w h,hv])
      have hem : G.neighborFinset i = ∅ := by ext j; simp [G,restricted_adj,h]
      rw [show F = frozen G q z from rfl,frozen_action,frozen_action,hem,sum_empty,sum_empty,hw]
  let v := fun j => E⁻¹ j y
  have hv (i : Site V N) : (E *ᵥ v) i = (1 : Matrix (Site V N) (Site V N) ℂ) i y := by
    change (E * E⁻¹) i y = _
    rw [E.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp he)]
  have hsolve : F *ᵥ v = fun i => (1 : Matrix (Site V N) (Site V N) ℂ) i y := by
    funext i
    by_cases h : i ∈ patch τ r x y
    · rw [← hi i v h,hv]
    · have hem : G.neighborFinset i = ∅ := by ext j; simp [G,restricted_adj,h]
      have hn : i ≠ y := fun heq => h (heq.symm ▸ hy)
      have h₁ := hv i
      rw [ho _ _ h, Matrix.one_apply_ne hn] at h₁
      have hv₀ := (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr fun heq => by simp [heq] at hz)
      rw [show F = frozen G q z from rfl,frozen_action,hem,sum_empty,hv₀,mul_zero,sub_zero,
        Matrix.one_apply_ne hn]
  have ht := congrArg (fun a => F⁻¹ *ᵥ a) hsolve
  dsimp only at ht
  rw [Matrix.mulVec_mulVec, F.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mulVec] at ht
  have hr := congrFun ht x
  change E⁻¹ x y = (F⁻¹ * (1 : Matrix (Site V N) (Site V N) ℂ)) x y at hr
  rw [mul_one] at hr
  exact hr.symm

end RandomLift.Local


namespace RandomLift.Green.Sites
open Local Blocks Boundary Sampling

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω τ : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Site V N} {m : Physical H}
    {G : SimpleGraph (Site V N)} [DecidableRel G.Adj] {R k : ℕ}
    {c L M C β K : ℝ} (P : Sites κ ν ω s r x y)

omit [DecidableEq α] in
theorem frozen_operator (hz : 0 < z.im) :
    P.A z = (frozen P.inside (Qedge ω z) z).submatrix P.core P.core := by
  let T := adjacency ω - Matrix.scalar (V × Fin N) z
  have hs (i : κ) (l) (hl : l ∉ Set.range P.f) : T (P.f (.inr i)) l = 0 := by
    have hn : P.f (.inr i) ≠ l := fun h => hl ⟨_,h⟩
    simp [T, adjacency, P.closed i l hl, Matrix.scalar_apply, Matrix.diagonal_apply, hn]
  have hu : IsUnit T := shift_isUnit (adjacency_hermitian _) hz
  have hK : IsUnit ((T⁻¹).submatrix P.f P.f) :=
    green_submatrix_isUnit (adjacency_hermitian _) hz P.inj
  ext i j
  have hi : ((P.K z)⁻¹).toBlocks₂₂ i j = T (P.core i) (P.core j) :=
    intact P.inj hu hK _ (hs i) _
  rw [A,reference, Matrix.sub_apply, hi, P.slot_diag]
  simp only [T, Matrix.submatrix_apply, frozen,Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, adjacency, adjMatrix_apply, P.inside_core, P.core_inj.eq_iff]
  by_cases hEq : i = j
  · subst j
    simp only [if_true,complement]
    have h := P.incidence (Qedge ω z) (fun _ _ h => Qedge_of_nonedge ω z h) i
    change (∑ j ∈ P.slotsAt (P.core i), frozenQ ω z r j) + _ = _ at h
    linear_combination -h
  · simp only [if_neg hEq,sub_zero]

omit [DecidableEq α] in
theorem frozen_inverse (hz : 0 < z.im) (hu : IsUnit (frozen P.inside (Qedge ω z) z)) :
    (P.A z)⁻¹ P.u P.t = (frozen P.inside (Qedge ω z) z)⁻¹ x y := by
  have hzero (i : κ) (a : Site V N) (ha : a ∉ Set.range P.core) :
      frozen P.inside (Qedge ω z) z (P.core i) a = 0 := by
    have hne : P.core i ≠ a := fun h => ha ⟨i,h⟩
    have h : ¬P.inside.Adj (P.core i) a := fun h => ha h.2.1
    simp [frozen,diagonal_apply,hne,adjMatrix_apply,h]
  rw [P.frozen_operator hz,(inverse_piece hu P.core_inj hzero).2,
    Matrix.submatrix_apply,core,core,P.start,P.finish]

omit [DecidableEq α] in
/-- B.compare when both interiors are obtained by removing pendant trees.
The local window is in the restored lift τ but the weight is always measured
on the original lift ω. No equality of the empirical weights is required. -/
theorem frozen_return [NeZero N] (h : Realm τ G R)
    (chart : Trim G P.inside (Set.range P.core))
    (window : Trim G (restricted τ k x y) (patch τ k x y))
    (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (had : ∀ i j, H.Adj i j → Qedge ω z i j ≠ 0)
    (hs : perturbation ω m z R * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    ‖localEntry τ k x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤
      2 * (residue ω z * pathTotal R L M K) := by
  have hx : x ∈ Set.range P.core := ⟨P.u,P.start⟩
  have hy : y ∈ Set.range P.core := ⟨P.t,P.finish⟩
  obtain ⟨hu,hc⟩ := chart.compare h hx hy hz reg had hs
  obtain ⟨hw,he⟩ := window.compare h (left_mem_pairBall ..) (right_mem_pairBall ..) hz reg had hs
  rw [P.frozen_inverse hz hu,← frozen_local τ k x y hz (Qedge ω z)
    (fun _ _ h => Qedge_of_nonedge ω z h) hw,two_mul]
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hc)

end RandomLift.Green.Sites

