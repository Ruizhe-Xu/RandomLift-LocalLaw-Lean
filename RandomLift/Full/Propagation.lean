import RandomLift.Full.Decay
import RandomLift.Full.SwitchChart

/-!
# B.propagation on an actual switching chart

The hypotheses on an interior use only the graph, the orientation and
multiplicity of the directed missing slots, and a lower bound on their
distance from each centre. The empirical perturbation is controlled by
the directed test.
-/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical

namespace RandomLift

section Iso
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem inverse_piece {A : Matrix ι ι ℂ} (hu : IsUnit A) {e : κ → ι}
    (he : Function.Injective e) (hoff : ∀ i j, j ∉ Set.range e → A (e i) j = 0) :
    IsUnit (A.submatrix e e) ∧ (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  have hi : A.submatrix e e * A⁻¹.submatrix e e = 1 := by
    ext i j
    calc
      _ = ∑ k ∈ univ.image e, A (e i) k * A⁻¹ k (e j) := by
        rw [sum_image he.injOn]; rfl
      _ = (A * A⁻¹) (e i) (e j) := by
        rw [Matrix.mul_apply]
        apply sum_subset (subset_univ _)
        intro k _ hk
        have h : k ∉ Set.range e := fun ⟨l,hl⟩ => hk (mem_image.mpr ⟨l,mem_univ _,hl⟩)
        rw [hoff _ _ h, zero_mul]
      _ = _ := by
        rw [A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
        simp [Matrix.one_apply, he.eq_iff]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hi),
    Matrix.inv_eq_right_inv hi⟩

end Iso

namespace Green
open Blocks Boundary Sampling Local

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Site V N}

def siteWeight (q : Weight V) (r : Groups J → Bool) (j : Groups J) :=
  if r j then q j.1.1.2 j.1.1.1 else q j.1.1.1 j.1.1.2

namespace Sites
variable (P : Sites κ ν ω s r x y)

def core (i : κ) : Site V N := P.f (.inr i)

def slotsAt (a : Site V N) := univ.filter (fun j => P.core (P.tail j) = a)
def countAt (a : Site V N) : ℝ := (P.slotsAt a).card

def shift (m : Physical H) (z : ℂ) (a : Site V N) : ℂ :=
  ∑ j ∈ P.slotsAt a, (frozenQ ω z r j - siteWeight (m.edge z) r j)

/-- The incidence condition holds for every on-edge test function. A
boundary slot is counted once, even when several share one tail. -/
structure Interior (G : SimpleGraph (Site V N)) [DecidableRel G.Adj] (R ℓ : ℕ) : Prop where
  sub : G ≤ liftGraph ω
  inner : ∀ i j, G.Adj (P.core i) (P.core j) ↔ (liftGraph ω).Adj (P.core i) (P.core j)
  closed : ∀ i a, G.Adj (P.core i) a → a ∈ Set.range P.core
  incidence : ∀ q : Weight V, (∀ i j, ¬H.Adj i j → q i j = 0) → ∀ i,
    (∑ j ∈ P.slotsAt (P.core i), siteWeight q r j) +
      (∑ a ∈ G.neighborFinset (P.core i), q (P.core i).1 a.1) = ∑ j, q (P.core i).1 j
  farX : ∀ j, G.Reachable x (P.core (P.tail j)) → ℓ ≤ G.dist x (P.core (P.tail j))
  farY : ∀ j, G.Reachable y (P.core (P.tail j)) → ℓ ≤ G.dist y (P.core (P.tail j))
  diameter : ∀ i j, G.dist i j ≤ 4*R+1
  cycles : G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w t, G.Adj u v ∧ G.Adj w t ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,t)}).IsAcyclic)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem core_inj : Function.Injective P.core := fun _ _ he => Sum.inr.inj (P.inj he)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem shift_le (m : Physical H) (z : ℂ) (a : Site V N) :
    ‖P.shift m z a‖ ≤ P.countAt a * directed ω m z := by
  refine (norm_sum_le _ _).trans ?_
  have h (j : Groups J) : ‖frozenQ ω z r j - siteWeight (m.edge z) r j‖ ≤ directed ω m z := by
    unfold frozenQ siteWeight
    split <;> exact directed_bound ω m z _ _
  simpa only [sum_const,nsmul_eq_mul,countAt] using
    (Finset.sum_le_sum (s := P.slotsAt a) fun j _ => h j)

omit [DecidableEq α] in
theorem slot_diag (i j : κ) :
    (inc P.tail * diagonal (frozenQ ω z r) * (inc P.tail)ᵀ) i j =
      if i=j then ∑ a ∈ P.slotsAt (P.core i), frozenQ ω z r a else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, inc_entry, ite_mul, mul_ite,
    mul_zero,zero_mul,mul_one,one_mul,slotsAt,P.core_inj.eq_iff]
  by_cases hi : i=j
  · subst j
    simp [Finset.sum_filter,eq_comm]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp_all
  rw [if_neg hi]
  apply sum_eq_zero
  intro a _
  by_cases h : i = P.tail a
  · simp [h,show j ≠ P.tail a from fun e => hi (h.trans e.symm)]
  · simp [h]

variable {P} {G : SimpleGraph (Site V N)} [DecidableRel G.Adj] {R ℓ : ℕ}
    (b : Interior P G R ℓ)

include b
omit [DecidableEq α] in
theorem Interior.operator (m : Physical H) (hz : 0 < z.im) :
    P.A z = (fill m z G - diagonal (P.shift m z)).submatrix P.core P.core := by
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
  simp only [T, Matrix.submatrix_apply, fill,Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, adjacency, adjMatrix_apply, b.inner, P.core_inj.eq_iff]
  by_cases hEq : i = j
  · subst j
    simp only [if_true]
    have h := b.incidence (m.edge z) (m.off z) i
    have hh := m.vdyson z hz (P.core i).1
    rw [neg_div] at hh
    unfold shift
    rw [sum_sub_distrib,neg_div]
    linear_combination -h + hh
  · simp only [if_neg hEq]


omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem Interior.count_le (a : Site V N) :
    P.countAt a ≤ (H.degree a.1 : ℝ) - G.degree a := by
  by_cases h : a ∈ Set.range P.core
  · obtain ⟨i,rfl⟩ := h
    let q : Weight V := fun i j => if H.Adj i j then 1 else 0
    have hh := b.incidence q (fun i j h => if_neg h) i
    have ht (j : Groups J) : siteWeight q r j = 1 := by
      unfold siteWeight
      split
      · exact if_pos j.1.2.1.symm
      · exact if_pos j.1.2.1
    have ht' (j : Site V N) (hj : j ∈ G.neighborFinset (P.core i)) :
        q (P.core i).1 j.1 = 1 := if_pos (b.sub ((G.mem_neighborFinset _ _).mp hj)).1
    have hv : ∑ j, q (P.core i).1 j = (H.degree (P.core i).1 : ℂ) := by
      simp [q, ← Finset.sum_filter, ← neighborFinset_eq_filter]
    rw [Finset.sum_congr rfl ht',hv] at hh
    simp only [ht,Finset.sum_const,nsmul_eq_mul,mul_one,card_neighborFinset_eq_degree] at hh
    rw [le_sub_iff_add_le,countAt]
    apply le_of_eq
    exact_mod_cast hh
  · have hem : P.slotsAt a = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      exact fun j hj => h ⟨P.tail j,(Finset.mem_filter.mp hj).2⟩
    rw [countAt,hem,card_empty,Nat.cast_zero]
    apply sub_nonneg.mpr
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun u hu => (H.mem_neighborFinset _ _).mpr
        (b.sub ((G.mem_neighborFinset _ _).mp hu)).1
    · intro u hu v hv he
      have huo := b.sub ((G.mem_neighborFinset _ _).mp hu)
      have hvo := b.sub ((G.mem_neighborFinset _ _).mp hv)
      exact Prod.ext he (by rw [← huo.2, ← hvo.2, he])


omit b [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem sum_count (P : Sites κ ν ω s r x y) (w : Site V N → ℝ) :
    ∑ i, w (P.core (P.tail i)) = ∑ u, P.countAt u * w u := by
  rw [← Finset.sum_fiberwise univ (fun i => P.core (P.tail i))]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _ ∈ P.slotsAt a, w a :=
      Finset.sum_congr rfl fun i hi => congrArg w (mem_filter.mp hi).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,countAt]

variable {m : Physical H} {c L M C β K : ℝ}

omit [DecidableEq α] in
/-- B.propagation. The same majorant works for the left and right
slot traces, with repetitions accounted for by the geometric incidence. -/
theorem Interior.propagation (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hβ : 0 < β)
    (hsmall : directed ω m z * (pathLength R * pathCut C K * (pathMass L M K/4)) ≤ 1/2) :
    IsUnit (P.A z) ∧
    (∀ i, ‖P.left z () i‖ ≤ 2 * Local.propagation L K β * β^ℓ) ∧
    (∀ i, ‖P.right z i ()‖ ≤ 2 * Local.propagation L K β * β^ℓ) ∧
    (∀ i, ∑ j, ‖(P.A z)⁻¹ i (P.tail j)‖^2 ≤ pathMass L M K) ∧
    (∑ i, ‖P.left z () i‖^2 ≤ pathMass L M K) ∧
    (∑ i, ‖P.right z i ()‖^2 ≤ pathMass L M K) := by
  have hn (a : Site V N) : 0 ≤ P.countAt a := Nat.cast_nonneg _
  obtain ⟨p,hdec⟩ := decay_frame hz reg b.sub hn b.count_le hβ b.diameter b.cycles
  have hr : 0 ≤ directed ω m z := (norm_nonneg _).trans (directed_bound ω m z x.1 y.1)
  have hL := reg.Ln
  have hK := reg.Kn
  have hC := reg.Cn
  have hM := reg.Mn
  have hd : 0 ≤ Local.propagation L K β := by unfold Local.propagation growth; positivity
  have hm₀ : 0 ≤ pathMass L M K := by
    apply le_max_of_le_left
    unfold pathBound edgeBound
    positivity
  have hrow (a : Site V N) : ∑ u, P.countAt u * (p.W a u)^2 ≤ pathMass L M K/4 := by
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
  let B := fill m z G - diagonal (P.shift m z)
  have hb : IsUnit B ∧ ∀ i j, ‖B⁻¹ i j‖ ≤ 2*p.W i j := by
    apply Tree.perturbSparse (fill_unit m hz b.sub) p.major
    intro i j
    calc
      _ ≤ directed ω m z * ∑ u, P.countAt u * p.W i u * p.W u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (P.shift_le m z u) (p.nonneg i u)) (p.nonneg u j)).trans_eq (by ring)
      _ ≤ directed ω m z * (pathLength R * pathCut C K * (pathMass L M K/4) * p.W i j) :=
        mul_le_mul_of_nonneg_left (hconv i j) hr
      _ ≤ _ := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hsmall (p.nonneg i j)).trans_eq (by ring)
  have hoff (i : κ) (a : Site V N) (ha : a ∉ Set.range P.core) : B (P.core i) a = 0 := by
    have hne : P.core i ≠ a := fun h => ha ⟨i,h⟩
    have hn : ¬ G.Adj (P.core i) a := fun h => ha (b.closed i a h)
    simp [B,fill,diagonal_apply,hne,adjMatrix_apply,hn]
  have hA : IsUnit (P.A z) ∧ (P.A z)⁻¹ = B⁻¹.submatrix P.core P.core := by
    rw [b.operator m hz]
    exact inverse_piece hb.1 P.core_inj hoff
  have hs : B⁻¹.IsSymm := by
    rw [Matrix.IsSymm,transpose_nonsing_inv]
    simp only [B,transpose_sub,(fill_symm m z G).eq,diagonal_transpose]
  have hx (i) : P.left z () i = B⁻¹ x (P.core (P.tail i)) := by
    rw [left,slotRow,point,restriction,hA.2]
    simp [core,P.start]
  have hy (i) : P.right z i () = B⁻¹ y (P.core (P.tail i)) := by
    rw [right,slotCol,point,restriction,hA.2,← hs.apply y (P.core (P.tail i))]
    simp [core,P.finish]
  have hmass (a : Site V N) : ∑ i, ‖B⁻¹ a (P.core (P.tail i))‖^2 ≤ pathMass L M K := by
    rw [sum_count P (fun u => ‖B⁻¹ a u‖^2)]
    exact (Tree.squareMass hn hb.2 a).trans
      ((mul_le_mul_of_nonneg_left (hrow a) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  refine ⟨hA.1,fun i => ?_,fun i => ?_,fun i => ?_,?_,?_⟩
  · rw [hx, mul_assoc]
    exact (hb.2 _ _).trans (mul_le_mul_of_nonneg_left
      (hdec.remote hd hβ.le reg.bl.le (b.farX i)) (by norm_num))
  · rw [hy, mul_assoc]
    exact (hb.2 _ _).trans (mul_le_mul_of_nonneg_left
      (hdec.remote hd hβ.le reg.bl.le (b.farY i)) (by norm_num))
  · rw [hA.2]
    exact hmass (P.core i)
  · simpa only [hx] using hmass x
  · simpa only [hy] using hmass y

end Sites
end Green
end RandomLift

