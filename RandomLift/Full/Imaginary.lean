import RandomLift.Full.DomainInputs

/-!
# Imaginary diagonal bound for a collar drawing

Use the absorption at each vertex of the *final* filled patch as the
weight of the forest rows. Deleting an edge increases these absorptions.
The forest Ward formula then controls the rows at the physical height.
The two finite cycle corrections preserve this estimate with the same
constants as for the slot masses.
-/

noncomputable section

open Finset Matrix SimpleGraph
open scoped Classical

namespace RandomLift.Local
open Exposure Continuation Scale

/-- Ward identity with a variable diagonal, including vertices where
the absorption is contributed solely by the spectral parameter. -/
theorem weighted_ward {X : Type*} [Fintype X] [DecidableEq X]
    {A Adj : Matrix X X ℂ} {d : X → ℂ}
    (hs : A.IsSymm) (he : A = Adj - diagonal d) (ha : Adj.IsHermitian)
    (hu : IsUnit A) (i : X) :
    (A⁻¹ i i).im = ∑ j, (d j).im * ‖A⁻¹ i j‖ ^ 2 := by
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
  simpa only [hv'] using ht.symm

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r R : ℕ} {ω : Lift H N} {m : Physical H} {z : ℂ}
    {G F : SimpleGraph (Site V N)} [DecidableRel G.Adj] [DecidableRel F.Adj]
    {c L M C β K : ℝ}

/-- Diagonal subtracted from the adjacency in the physical filling. -/
def absorption (m : Physical H) (z : ℂ)
    (G : SimpleGraph (Site V N)) [DecidableRel G.Adj] (i : Site V N) : ℂ :=
  -1 / m.vertex z i.1 - ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1

theorem absorption_pos (m : Physical H) (hz : 0 < z.im) (hG : G ≤ liftGraph ω)
    (i : Site V N) : 0 < (absorption m z G i).im := by
  have h := fill_loss m hz hG (fun i j hij => (m.epos z hz i j hij).le) i
  rw [zero_mul,add_zero] at h
  exact hz.trans_le h

theorem absorption_anti (m : Physical H) (hz : 0 < z.im)
    (hF : F ≤ G) (hG : G ≤ liftGraph ω) (i : Site V N) :
    (absorption m z G i).im ≤ (absorption m z F i).im := by
  simp only [absorption,Complex.sub_im,Complex.im_sum]
  apply sub_le_sub_left
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    exact (G.mem_neighborFinset i j).mpr (hF ((F.mem_neighborFinset i j).mp hj))
  · intro j hj _
    exact (m.epos z hz i.1 j.1 (hG ((G.mem_neighborFinset i j).mp hj)).1).le

omit [DecidableRel H.Adj] in
theorem fill_im (m : Physical H) (z : ℂ) (hu : IsUnit (fill m z G)) (i : Site V N) :
    ((fill m z G)⁻¹ i i).im = ∑ j, (absorption m z G j).im * ‖(fill m z G)⁻¹ i j‖^2 := by
  have ha : (G.adjMatrix ℂ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [adjMatrix_apply,G.adj_comm]
    split <;> simp
  exact weighted_ward (fill_symm m z G) rfl ha hu i

omit [DecidableRel H.Adj] in
theorem vertex_height (m : Physical H) (z : ℂ) (i : V) : (m.vertex z i).im ≤ height m z :=
  (le_abs_self _).trans (le_max₀ (fun i => |(m.vertex z i).im|) (mem_univ i))

def absorptionBase (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (hL : 1 ≤ L) (hh : 0 < height m z) (hG : G ≤ liftGraph ω) (d : ℕ) :
    BaseFrame m z G (fun j => (absorption m z G j).im / height m z) d L (M+L^2) C := by
  intro F inst hF ht hd
  have f := filled_forest m hz (hF.trans hG) ht
  refine ⟨fun i j => ‖(fill m z F)⁻¹ i j‖,fun _ _ => le_rfl,
    fun i j => congrArg norm (f.sym i j),
    f.bounded reg.degree reg.Ln reg.cpos reg.vertex reg.upper reg.potential,?_,
    f.cut reg.lower (fun i j => add_le_add (Nat.cast_le.mpr (hd i j)) le_rfl)⟩
  intro i
  refine le_trans ?_ ((one_le_pow₀ hL).trans (le_add_of_nonneg_left reg.Mn))
  apply le_of_mul_le_mul_left _ hh
  rw [mul_one]
  refine le_trans ?_ (vertex_height m z i.1)
  rw [← f.diag i,fill_im m z f.unit,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']
  exact mul_le_mul_of_nonneg_right (absorption_anti m hz hF hG j) (sq_nonneg _)

/-- The physical imaginary diagonal has a height bound with no radius
factor, including the case of a cycle in the local neighbourhood. -/
theorem localGreen_im (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (hL : 1 ≤ L) (hr : 3*r+1 ≤ R)
    (hg : ∀ a, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) a R)))
    (x : Site V N) :
    (localGreen ω r x x m z).im ≤ pathMass L M K * height m z := by
  let G := restricted ω r x x
  have hG : G ≤ liftGraph ω := fun _ _ h => h.2.2
  have hh := (m.vpos z hz x.1).trans_le (vertex_height m z x.1)
  let b := fun j => (absorption m z G j).im / height m z
  have hb (i) : 0 ≤ b i := (div_pos (absorption_pos m hz hG i) hh).le
  obtain ⟨hd,hc⟩ := global_pairBall hr hg (restricted_adj ω r x x)
  obtain ⟨p⟩ := assemble (G := G) (ω := ω) hz reg hG hb
    (absorptionBase hz reg hL hh hG _) hd hc
  have hin : x ∈ patch ω r x x := left_mem_pairBall ..
  rw [localGreen,localEntry,fill_ext ω r x x m (restricted_adj ω r x x) hz,
    if_neg (fun he => he.2 hin),fill_im m z (fill_unit m hz hG),mul_comm (pathMass ..)]
  have hrow : ∑ j, b j * p.W x j ^ 2 ≤ pathMass L M K := by
    apply le_trans _ (le_max_right ..)
    have h := p.rows x
    exact h.trans (le_mul_of_one_le_left ((sum_nonneg fun j _ =>
      mul_nonneg (hb j) (sq_nonneg (p.W x j))).trans h) (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left hrow hh.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc,show b j = _ / height m z from rfl,mul_div_cancel₀ _ hh.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (p.major x j) _)
    (absorption_pos m hz hG j).le

variable {J γ δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ} {g : Regime N}

/-- The event at level one already supplies the diagonal test for
the actual Green function, before the contraction to level one half. -/
theorem draw_im [NeZero N] {D T c₀ L₀ : ℝ} (hz : g.d.Inside z)
    (reg : Constants m z c L M C β K) (hL : 1 ≤ L) (hr : 3*r+1 ≤ R)
    (hg : ∀ a, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) a R)))
    (sz : Sizes g m (pathMass L M K) (pathCut C K) D T c₀ L₀)
    (p : Paths g m r ω (pathMass L M K) (pathCut C K) D T)
    (ok : (g.profile m r ω).Omega 1 z) (x : Site V N) :
    (green (adjacency ω) z x x).im ≤
      pathMass L M K * (height m z + g.envelope m z + g.eps m z) := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have hp := g.d.hb.trans_le ha.2
  have he := g.env_pos m ha
  have hu : directed ω m z ≤ 1 * g.envelope m z := ok.2.1
  rw [one_mul] at hu
  have ht := size_test sz ha (by linarith only [hu,he] :
    directed ω m z ≤ 3*g.envelope m z)
  have hk := (p.data _ hz).kernel hp sz.Mpos sz.Cpos ht
  have hm := change ω r x x z (ok.1.2 x x) (hk.phys x x) (hk.empirical x x) (hk.mass x x)
    he.le (fun i j => (directed_bound ω m z i j).trans hu)
  have hm' := (Complex.im_le_norm _).trans hm
  have hd := (Complex.im_le_norm _).trans (discrepancy_bound ω r x x z)
  have hr' : 0 ≤ residue ω z := max₀_nonneg _ _
  have hε : residue ω z + discrepancy ω r z ≤ 1 * g.eps m z := ok.2.2
  have hloc := localGreen_im hp reg hL hr hg x
  unfold localGreen at hloc
  rw [Complex.sub_im] at hd hm'
  linarith only [hm',hd,hr',hε,hloc,le_mul_of_one_le_left (g.eps_pos m ha).le p.one]

theorem Regular.draw_im [NeZero N] (reg : Regular m S δ J c) (hd : 3 ≤ H.maxDegree)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g) (sz : CostSizes g m γ J c)
    (hω : ω ∈ barOmega H N (typicalRadius H.maxDegree N γ) γ)
    (hz : g.d.Inside z)
    (ok : (g.profile m (localRadius H.maxDegree N γ) ω).Omega 1 z)
    (x : Site V N) :
    (green (adjacency ω) z x x).im ≤
      M₀ (Fintype.card V) J * (height m z + g.envelope m z + g.eps m z) := by
  obtain ⟨he,hp,hb⟩ := can.inner hz
  obtain ⟨_,h⟩ := reg.point z he hp hb
  obtain ⟨p,_⟩ := reg.comparisons hd sz.deg can ω hω
  exact Local.draw_im hz (h.constants hp sz.deg) (one_le_pow₀ reg.one) can.rsize
    (barOmega_oneCycle hω) sz p ok x

end RandomLift.Local
