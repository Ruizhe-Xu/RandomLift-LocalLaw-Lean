import RandomLift.Full.ResidualReady

/-!
# The donor bounds at canonical scales

All constants in this file depend exclusively on the uniform entry and
nondegeneracy bounds. They are independent of the lift, the spectral
parameter, the number of sheets, and the selected row of coefficients.
-/

noncomputable section
open Filter Finset

namespace RandomLift.Residual
open Local Algebra Sampling

namespace UniformBounds

variable (b : UniformBounds)

def pairConstant := (b.a + (b.a+b.w)/b.c + b.w)/b.d

theorem pair_nonneg : 0 ≤ b.pairConstant := by
  have h := b.hc
  have ha := b.a0
  have hw := b.w0
  have hd := b.d0
  unfold pairConstant
  positivity

def radiusConstant := Thresholds.widthConstant b.U b.c b.a b.w
def remainderConstant := Thresholds.biasConstant b.U (2*b.U) b.c b.a b.w
def meanConstant := b.remainderConstant + b.U/b.c*b.U*(1/2)

theorem radius_nonneg : 0 ≤ b.radiusConstant := by
  have hu := b.hu
  have hc := b.hc
  have ha := b.a0
  have hw := b.w0
  unfold radiusConstant Thresholds.widthConstant
  positivity

theorem remainder_nonneg : 0 ≤ b.remainderConstant := by
  have hu := b.hu
  have hc := b.hc
  have ha := b.a0
  have hw := b.w0
  unfold remainderConstant Thresholds.biasConstant Thresholds.widthConstant
  positivity

theorem mean_nonneg : 0 ≤ b.meanConstant := by
  have hu := b.hu
  have hc := b.hc
  have hr := b.remainder_nonneg
  unfold meanConstant
  positivity

theorem eventually_narrow : ∀ᶠ L : ℝ in atTop, b.a * (1/L) ≤ b.c/2 := by
  have ht : Tendsto (fun L : ℝ => b.a * (1/L)) atTop (nhds 0) := by
    simpa only [one_div, mul_zero] using
      ((tendsto_const_nhds (x := b.a)).mul tendsto_inv_atTop_zero)
  exact ht.eventually (ge_mem_nhds (half_pos b.hc))

end UniformBounds

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {m : Local.Physical H} {z : ℂ} {i j : V}
  {p : Thresholds} {b : UniformBounds} {bad : Finset (Fin N)}
  {e L f : ℝ}

/-- Full G.mean, for the accepted and zero-filled populations. -/
structure DonorControl (ω : Lift H N) (z : ℂ) (i j : V) (bad : Finset (Fin N))
    (b : UniformBounds) (e L : ℝ) : Prop where
  nonempty : (univ \ bad).Nonempty
  pointwise : ∀ x, x ∉ bad → ‖donorValue ω z i j x - Qedge ω z i j‖ ≤ b.radiusConstant*e
  width : ∀ x, ‖population ω z i j bad x‖ ≤ b.radiusConstant*e
  centered : ‖donorAvg ω z i j bad - Qedge ω z i j +
    Qedge ω z i j * Qvertex ω z j * edgeR ω z i j‖ ≤
      (b.radiusConstant + b.remainderConstant) * e^2
  bias : ‖avg univ (population ω z i j bad)‖ ≤ b.meanConstant * ((1/L)^3*e)
  positive : 0 < e
  vertexLower : b.c ≤ ‖Qvertex ω z i‖
  edgeLower : b.c ≤ ‖Qedge ω z i j‖
  entry : EntryBound ω z b.U
  fluct : Fluct ω z i j bad (b.a*e) (2*b.U)
  excess : ∀ x, x ∉ bad → ‖zeta ω z i j x‖ ≤ b.w*e
  det : ∀ x, x ∉ bad → b.d ≤ ‖localDet ω z i j x‖
  residualSmall : ‖Qvertex ω z j * edgeR ω z i j‖ ≤ 1/2

theorem donor_control [NeZero N] (hz : 0 < z.im) (h : H.Adj i j)
    (hs : Regular ω z i j bad p) (hi : b.c ≤ ‖Qvertex ω z i‖)
    (hu : p.U = b.U) (hM : p.M = 2*b.U) (hr : p.r = b.a*e) (hb : p.b = b.w*e)
    (he : 0 < e) (he' : e < 1) (heL : e ≤ (1/L)^3) (hc : p.r ≤ b.c/2)
    (hf : fraction bad ≤ f) (hfe : f ≤ e^2)
    (hedge : b.c ≤ ‖Qedge ω z i j‖) (hdet : (b.a+b.w)*e ≤ b.d)
    (hres : ‖Qvertex ω z j * edgeR ω z i j‖ ≤ 1/2)
    (hT : ‖edgeR ω z i j‖ ≤ (1/L)^3*e/2) : DonorControl ω z i j bad b e L := by
  have hcr : p.r < b.c := hc.trans_lt (half_lt_self b.hc)
  have hr₀ : 0 ≤ p.r := hr.symm ▸ mul_nonneg b.a0 he.le
  have hM₀ : 0 ≤ p.M := by rw [hM]; exact mul_nonneg (by norm_num) b.hu
  have hw : p.width b.c ≤ b.radiusConstant*e := by
    have hh := Thresholds.width_rate b.hc he.le b.a0 b.w0 hr.le hb.le hc
    rwa [hu] at hh
  have hbw : p.bias b.c f ≤ b.remainderConstant*e^2 := by
    have hh := Thresholds.bias_rate b.hc he.le b.a0 b.w0 hr₀ hM₀ hr.le hb.le hc hfe
    rwa [hu,hM] at hh
  have ht : e^2 ≤ (1/L)^3 * e := by
    rw [sq]; exact mul_le_mul_of_nonneg_right heL he.le
  have htotal : p.totalBias b.c f ((1/L)^3 * e / 2) ≤ b.meanConstant * ((1/L)^3 * e) := by
    have hh := Thresholds.totalBias_rate b.hc he.le b.a0 b.w0 hr₀ hM₀ hr.le hb.le hc hfe ht
      (show (1/L)^3 * e / 2 ≤ (1/2) * ((1/L)^3*e) by linarith)
    rwa [hu,hM] at hh
  have hn : (univ \ bad).Nonempty := by
    have he₂ : e^2 < 1 := by nlinarith only [he,he']
    have hfrac := hf.trans_lt (hfe.trans_lt he₂)
    unfold fraction at hfrac
    rw [inv_mul_lt_iff₀ (by positivity),mul_one] at hfrac
    have hcard : bad.card < (univ : Finset (Fin N)).card := by rw [card_univ]; exact_mod_cast hfrac
    exact sdiff_nonempty_of_card_lt_card hcard
  have hd := donor_tests hz h hs hr₀ hM₀ hcr hi hf hT
  have hp : b.d+p.r+p.b ≤ ‖pairAvg ω z i j‖ := by
    rw [pairAvg_eq ω hz i j,norm_mul,norm_neg]
    refine le_trans ?_ (mul_le_mul hi hedge b.hc.le (norm_nonneg _))
    rw [hr,hb]
    unfold UniformBounds.d at hdet ⊢
    linarith only [hdet]
  have hu' := hs.entry
  have hf' := hs.fluct
  rw [hu] at hu'
  rw [hr,hM] at hf'
  have hl (x) (hx : x ∉ bad) : b.d ≤ ‖localDet ω z i j x‖ := by
    have h₁ := norm_sub_norm_le (pairAvg ω z i j) (middle ω z i j x)
    rw [norm_sub_rev] at h₁
    have h₂ := norm_sub_norm_le (middle ω z i j x) (-zeta ω z i j x)
    rw [norm_neg, sub_neg_eq_add] at h₂
    rw [det_identity, norm_neg]
    linarith only [hp, regular_good hz h hs hx, hs.fluct.bin x hx, h₁, h₂]
  refine ⟨hn,fun x hx => (donor_width hz h hs hr₀ hcr hi hx).trans hw,
    fun x => (hd.1 x).trans hw, ?_, hd.2.trans htotal, he,hi,hedge,hu',hf',
    fun _ hx => (regular_good hz h hs hx).trans hb.le, hl,hres⟩
  rw [add_mul]
  apply (donor_average hz h hs hr₀ hM₀ hcr hi hf hn).trans
  have hw' := hw.trans (mul_le_of_le_one_right b.radius_nonneg he'.le)
  exact add_le_add ((mul_le_mul hfe hw' (p.width_nonneg hr₀ hcr) (sq_nonneg _)).trans_eq
    (mul_comm ..)) hbw

end RandomLift.Residual

namespace RandomLift.Local

open Scale Residual Exposure

variable {V : Type*} [LinearOrder V] [Fintype V]
  {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Uniform G.mean for canonical regimes. A single physical comparison
majorant is sufficient for all donor directions and all tested graphs. -/
theorem eventually_donor_control (hd : 3 ≤ H.maxDegree)
    (γ β δ : ℝ) (a b₀ : ℕ) (S : Finset ℝ) (B : Bands) (m : Physical H)
    (b : UniformBounds) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → 2*g.κ ≤ 1-γ →
      ∀ {C D R : ℝ}, Sizes g m M C D R b.c g.L →
      ∀ z (hz : g.d.Inside z),
      ∀ ω ∈ barOmega H N (typicalRadius H.maxDegree N γ) γ,
      ∀ p : Paths g m (localRadius H.maxDegree N γ) ω M C D R,
      (∀ x y, 2*(p.data z hz).W x y x y + 1 ≤ b.U) →
      (g.profile m (localRadius H.maxDegree N γ) ω).Omega 1 z →
      residue ω z ≤ (1/g.L)^3*g.eps m z/2 →
      ∀ i j, H.Adj i j →
        DonorControl ω z i j (excludedLabels ω (typicalRadius H.maxDegree N γ) i)
          b (g.eps m z) g.L := by
  filter_upwards [(lengthScale_growth hd).eventually (b.eventually_small (lossFactor V M)),
    (lengthScale_growth hd).eventually b.eventually_narrow,
    (lengthScale_growth hd).eventually (eventually_ge_atTop (7 + Real.sqrt M)),
    lengthScale_absorb hd 7 (by norm_num : (0:ℝ) < 1)]
    with N hsmall hnarrow hlarge hsize
  intro g can hκ C D R sz z hz ω hgeo data hdata ok hT i j hij
  have hN := zero_lt_one.trans_le can.pos
  haveI : NeZero N := ⟨by exact_mod_cast hN.ne'⟩
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have hL := g.log_pos
  have ham := can.amin
  rw [← can.log] at hsmall hlarge hsize hnarrow
  rw [Real.rpow_one] at hsize
  have hf : (N : ℝ)^γ/N ≤ (g.eps m z)^2 := by
    have hh := can.geometry_le_eps_sq (by rwa [← can.κeq]) ha m
    rwa [Real.rpow_sub hN, Real.rpow_one] at hh
  have he : g.eps m z ≤ (1/g.L)^5 := by
    apply (can.eps_upper ha (sz.vertex _ ha) hM).trans
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    apply (mul_le_mul_of_nonneg_right hlarge (pow_nonneg hL.le 5)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ g.hL (by omega)
  have he₁ : g.eps m z < 1 :=
    (hsmall.e_small he).trans_lt (hsmall.half.trans_lt (by norm_num))
  have heL := he.trans (hsmall.pow (show 3 ≤ 5 by decide))
  obtain ⟨p,hp,ht,hu,_,_,_,_,hpr,hpb,hpM⟩ :=
    b.witnesses_with_widths hsmall ha (by rwa [can.aeq]) hsize he (by positivity) hf
  have hpr' : p.r ≤ b.c/2 :=
    hpr.le.trans ((mul_le_mul_of_nonneg_left (hsmall.e_small he) b.a0).trans hnarrow)
  have hz' := g.d.hb.trans_le ha.2
  have hru := rulers_of_sizes hp hz sz ht
  have hrad := can.rsize
  have hcomp : TreeComparison ω z i j (localRadius H.maxDegree N γ)
      (excludedLabels ω (typicalRadius H.maxDegree N γ) i)
      (p.U-g.eps m z) ((N:ℝ)^γ/N) := by
    apply tree_comparison hgeo (by omega) le_rfl hij
    intro x y
    have hd' : directed ω m z ≤ 1*g.envelope m z := ok.2.1
    have ht' := size_test sz ha (by linarith only [hd',g.env_pos m ha] :
      directed ω m z ≤ 3*g.envelope m z)
    apply (((data.data z hz).compare hz' sz.Mpos sz.Cpos ht' x y).2 x y).trans
    rw [hu]
    linarith only [hdata x y, he₁]
  have hs := regular_of_omega hz' hij hp ok hru hcomp
  have helow : b.c ≤ ‖Qedge ω z i j‖ := by
    have hh := norm_sub_norm_le (m.edge z i j) (Qedge ω z i j)
    rw [norm_sub_rev] at hh
    have hd' : directed ω m z ≤ 1*g.envelope m z := ok.2.1
    linarith only [hh,directed_bound ω m z i j,hd',sz.edge z hz i j hij,sz.elo z hz i j hij,
      sz.close z hz,b.hc]
  have hdet := (mul_le_mul_of_nonneg_left (hsmall.e_small he)
    (add_nonneg b.a0 b.w0)).trans hsmall.det
  have hres : ‖Qvertex ω z j * edgeR ω z i j‖ ≤ 1/2 := by
    have hU : b.U ≤ b.w := by
      have hp' := b.hu
      unfold UniformBounds.w UniformBounds.a
      nlinarith
    have he' := g.eps_pos m ha
    have hh : (1/g.L)^3 ≤ 1 := pow_le_one₀ (by positivity)
      (div_le_one_of_le₀ g.hL hL.le)
    have hq := norm_Qvertex hs.entry j
    rw [hu] at hq
    have hw := (mul_le_mul hU (hsmall.e_small he) he'.le b.w0).trans hsmall.width
    rw [norm_mul]
    exact (mul_le_mul hq ((residue_bound ω z hij).trans hT)
      (norm_nonneg _) b.hu).trans (by
        linarith only [hw,mul_le_mul_of_nonneg_right hh (mul_nonneg b.hu he'.le)])
  refine donor_control hz' hij hs (hru.lower hz' ok i) hu hpM hpr hpb
    (g.eps_pos m ha) he₁ heL hpr' ?_ hf helow hdet hres ((residue_bound ω z hij).trans hT)
  simpa [Algebra.fraction, div_eq_mul_inv, mul_comm] using hcomp.count

end RandomLift.Local
