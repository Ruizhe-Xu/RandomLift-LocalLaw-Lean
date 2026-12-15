import RandomLift.Full.Kernel
import RandomLift.Full.Start

/-!
# Exact finite tree columns

Orient a simple path away from the column root. At each visited vertex
the equations of all forward subtrees eliminate their contributions.
The induction is on the number of still available vertices.
-/

noncomputable section
open Matrix SimpleGraph Finset
open scoped Classical
namespace RandomLift.Local

section Column
variable {X : Type*} {G : SimpleGraph X} {i j k y : X}

def walkFactor (a : X → X → ℂ) {i j : X} : G.Walk i j → ℂ
  | .nil => 1
  | .cons' u v _ _ p => -a u v * walkFactor a p

theorem walkFactor_append (a : X → X → ℂ) (p : G.Walk i j) (q : G.Walk j k) :
    walkFactor a (p.append q) = walkFactor a p * walkFactor a q := by
  induction p with
  | nil => simp [walkFactor]
  | cons h p ih => rw [Walk.cons_append, walkFactor, walkFactor, ih, mul_assoc]

theorem forward_isPath (ht : G.IsAcyclic) {h : G.Adj j i} {p : G.Walk i y}
    (hp : (Walk.cons h p).IsPath) (hk : G.Adj j k) (hne : k ≠ i) :
    (Walk.cons hk.symm (Walk.cons h p)).IsPath := by
  refine (Walk.cons_isPath_iff _ _).mpr ⟨hp, ?_⟩
  intro hmem
  let q := Walk.cons h p
  have hb := isBridge_iff_adj_and_forall_walk_mem_edges.mp
    (isAcyclic_iff_forall_adj_isBridge.mp ht hk)
  have hs := q.edges_takeUntil_subset hmem (hb.2 _)
  rw [show q = Walk.cons h p from rfl, Walk.edges_cons, List.mem_cons] at hs
  rcases hs with he | he
  · simp only [Sym2.eq_iff] at he
    rcases he with ⟨_,he⟩ | ⟨_,he⟩
    · exact hne he
    · exact hk.ne he.symm
  · exact ((Walk.cons_isPath_iff _ _).mp hp).2 (p.fst_mem_support_of_mem_edges he)

variable [Fintype X] [DecidableEq X] [DecidableRel G.Adj]
    {a : X → X → ℂ} {m v : X → ℂ}

/-- The homogeneous equations hold away from the root on its component. -/
def ColumnLaw (G : SimpleGraph X) [DecidableRel G.Adj] (a : X → X → ℂ)
    (m v : X → ℂ) (y : X) : Prop :=
  ∀ i, G.Reachable i y →
    (∑ j ∈ G.neighborFinset i, (v j + a i j * v i)) + (1 / m i) * v i =
      if i = y then 1 else 0

theorem column_step (ht : G.IsAcyclic) (ha : ∀ i j, G.Adj i j → a i j ≠ 0)
    (hm : ∀ i j, G.Adj i j → 1 / m j = 1 / a i j - a j i)
    (hv : ColumnLaw G a m v y) (h : G.Adj j i) (p : G.Walk i y)
    (hp : (Walk.cons h p).IsPath) :
    v j = -a i j * v i := by
  suffices ∀ n : ℕ, Fintype.card X ≤ n + p.length → v j = -a i j * v i by
    exact this (Fintype.card X) (by omega)
  intro n
  induction n generalizing i j with
  | zero =>
    intro hh
    have hs := hp.length_lt
    rw [Walk.length_cons] at hs
    omega
  | succ n ih =>
    intro hh
    have hn : j ≠ y := fun e => ((Walk.cons_isPath_iff _ _).mp hp).2
      (e.symm ▸ p.end_mem_support)
    have ht' : ∑ k ∈ (G.neighborFinset j).erase i, (v k + a j k * v j) = 0 := by
      apply sum_eq_zero
      intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      have h' := (G.mem_neighborFinset j k).mp hk
      rw [ih h'.symm (Walk.cons h p) (forward_isPath ht hp h' hne) (by
        rw [Walk.length_cons]; omega)]
      ring
    have he := hv j (Walk.cons h p).reachable
    rw [if_neg hn, ← sum_erase_add _ _ ((G.mem_neighborFinset _ _).mpr h), ht', zero_add,
      hm i j h.symm] at he
    have he' : v j / a i j = -v i := by
      rw [sub_mul, div_mul_eq_mul_div, one_mul] at he
      linear_combination he
    rw [div_eq_iff (ha i j h.symm)] at he'
    rw [he']
    ring

theorem column_path (ht : G.IsAcyclic) (ha : ∀ i j, G.Adj i j → a i j ≠ 0)
    (hm : ∀ i j, G.Adj i j → 1 / m j = 1 / a i j - a j i)
    (hm' : ∀ i, m i ≠ 0) (hv : ColumnLaw G a m v y)
    (p : G.Walk i y) (hp : p.IsPath) : v i = m y * walkFactor a p.reverse := by
  induction p with
  | @nil u =>
    have hsum : ∑ j ∈ G.neighborFinset u, (v j + a u j * v u) = 0 := by
      apply sum_eq_zero
      intro j hj
      have h := (G.mem_neighborFinset _ _).mp hj
      rw [column_step ht ha hm hv h.symm .nil (by simp [h.ne.symm])]
      ring
    have he := hv _ Reachable.rfl
    rw [hsum, zero_add, if_pos rfl, div_mul_eq_mul_div, one_mul, div_eq_iff (hm' _), one_mul] at he
    simpa [walkFactor] using he
  | cons h p ih =>
    rw [column_step ht ha hm hv h p hp, ih hv ((Walk.cons_isPath_iff _ _).mp hp).1,
      Walk.reverse_cons, walkFactor_append, walkFactor, walkFactor]
    ring

end Column

section Forest
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
    {N : ℕ} {G : SimpleGraph (Site V N)} [DecidableRel G.Adj]
    {A : Matrix (Site V N) (Site V N) ℂ} {i j : Site V N}

def treeWeight (m : Physical H) (z : ℂ) {i j : Site V N} (p : G.Walk i j) : ℂ :=
  walkFactor (fun u v => m.edge z u.1 v.1) p

theorem forest_entry (m : Physical H) {z : ℂ} (hz : 0 < z.im)
    {G : SimpleGraph (Site V N)} [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (ha : ∀ i j, G.Adj i j → H.Adj i.1 j.1)
    (hu : IsUnit A)
    (he : ∀ (v : Site V N → ℂ) i, (A *ᵥ v) i = (∑ j ∈ G.neighborFinset i, v j) +
      (1 / m.vertex z i.1 + ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1) * v i)
    {i j : Site V N} (p : G.Walk i j) (hp : p.IsPath) :
    A⁻¹ j i = m.vertex z i.1 * treeWeight m z p := by
  let v := A⁻¹ *ᵥ Pi.single i 1
  have hv : ColumnLaw G (fun a b => m.edge z a.1 b.1) (fun a => m.vertex z a.1) v i := by
    intro k _
    have hid := he v k
    have hh : A *ᵥ v = Pi.single i 1 := by
      unfold v
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
    rw [hh, Pi.single_apply] at hid
    rw [sum_add_distrib, ← sum_mul, hid]
    ring
  have h := column_path (G := G) (v := v) (y := i) (i := j) ht (a := fun a b => m.edge z a.1 b.1)
    (m := fun a => m.vertex z a.1)
    (fun a b hab => norm_pos_iff.mp ((m.epos _ hz _ _ (ha a b hab)).trans_le (Complex.im_le_norm _)))
    (fun a b hab => dyson_head_identity (m := m.vertex z) (mE := m.edge z) (i := a.1) (j := b.1)
      (m.vdyson z hz b.1) (m.edyson z hz _ _ (ha a b hab)))
    (fun a => norm_pos_iff.mp ((m.vpos _ hz _).trans_le (Complex.im_le_norm _)))
    hv p.reverse (p.isPath_reverse_iff.mpr hp)
  unfold v at h
  rw [Walk.reverse_reverse, Matrix.mulVec_single_one,
    Matrix.transpose_apply] at h
  exact h

theorem forest_zero (m : Physical H) {z : ℂ}
    (hu : IsUnit A)
    (he : ∀ (v : Site V N → ℂ) i, (A *ᵥ v) i = (∑ j ∈ G.neighborFinset i, v j) +
      (1 / m.vertex z i.1 + ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1) * v i)
    (h : ¬ G.Reachable i j) : A⁻¹ j i = 0 := by
  let v := A⁻¹ *ᵥ Pi.single i 1
  let w := fun k => if G.Reachable i k then v k else 0
  have hid : A *ᵥ v = Pi.single i 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  have heq : v = w := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    funext k
    by_cases hk : G.Reachable i k
    · rw [he, he, show w k = v k by simp [w,hk]]
      congr 1
      exact sum_congr rfl fun l hl => by
        simp [w, hk.trans ((G.mem_neighborFinset _ _).mp hl).reachable]
    · have hv : (A *ᵥ v) k = 0 := by
        rw [hid, Pi.single_eq_of_ne]
        exact fun hki => hk (by rw [hki])
      rw [hv, he, show w k = 0 by simp [w,hk], mul_zero, add_zero]
      symm
      apply sum_eq_zero
      intro l hl
      exact if_neg (fun hl' => hk (hl'.trans ((G.mem_neighborFinset _ _).mp hl).symm.reachable))
  have h' := congrFun heq j
  rw [show w j = 0 by simp [w,h]] at h'
  simpa only [v, Matrix.mulVec_single_one, Matrix.transpose_apply] using h'

end Forest

/-- A variable-diagonal Ward estimate for an arbitrary symmetric inverse. -/
theorem forest_mass {X : Type*} [Fintype X] [DecidableEq X]
    {A Adj : Matrix X X ℂ} {d : X → ℂ} {b : X → ℝ} {c M : ℝ}
    (hs : A.IsSymm) (he : A = Adj - diagonal d) (ha : Adj.IsHermitian)
    (hb : ∀ i, c*b i ≤ (d i).im) (hc : 0 < c)
    (hm : ∀ i, (A⁻¹ i i).im ≤ c*M) (hu : IsUnit A) (i : X) :
    ∑ j, b j * ‖A⁻¹ i j‖ ^ 2 ≤ M := by
  let v := A⁻¹ *ᵥ Pi.single i 1
  have hv : A *ᵥ v = Pi.single i 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
  have hq : (star v ⬝ᵥ (diagonal d *ᵥ v)).im = ∑ j, (d j).im * ‖v j‖ ^ 2 := by
    rw [dotProduct, Complex.im_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_left_comm,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_zero, zero_add]
  have ht := congrArg (fun w => (star v ⬝ᵥ w).im) hv
  dsimp only at ht
  rw [he, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hermitian_form_real ha,
    hq, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_im,
    zero_sub, neg_inj] at ht
  have hsym : A⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hs.eq]
  have hv' (j : X) : v j = A⁻¹ i j := by
    unfold v
    rw [Matrix.mulVec_single_one, Matrix.transpose_apply, hsym.apply]
  apply le_of_mul_le_mul_left _ hc
  apply le_trans _ (hm i)
  rw [show A⁻¹ i i = v i from (hv' i).symm, ← ht, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [hv', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)

end RandomLift.Local
end
