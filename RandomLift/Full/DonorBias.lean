import RandomLift.Full.TreeComparison
import RandomLift.Full.Detection

/-!
# Signed donor tests on the actual lift

The deterministic inputs are the same geometric event and numerical
rulers as in the residual improvement. We derive the two estimates used
by the concentration argument for every row of fixed complex coefficients.
-/

noncomputable section

namespace RandomLift.Residual
open Finset RandomLift.Algebra RandomLift.Sampling

namespace Thresholds

variable (p : Thresholds)

/-- Deviation of an individual donor from its edge coordinate. -/
def width (c : ℝ) : ℝ := (p.b + p.r + p.U/c * p.r)/(c-p.r)

/-- Fluctuation and exceptional set costs in the signed donor identity. -/
def bias (c f : ℝ) : ℝ :=
  (p.r*p.width c + f*(p.U^2 + p.U + p.U^2 + p.M + (p.U/c)*p.M)
    + 2*(p.r^2 + f*p.M^2)) / c

/-- Total mean cost when every empirical residual is at most T. -/
def totalBias (c f T : ℝ) : ℝ := p.bias c f + p.U/c * p.U * T

theorem width_nonneg {c : ℝ} (hr : 0 ≤ p.r) (hcr : p.r < c) :
    0 ≤ p.width c :=
  div_nonneg (add_nonneg (add_nonneg p.hb hr)
    (mul_nonneg (div_nonneg p.hU (hr.trans hcr.le)) hr)) (sub_nonneg.mpr hcr.le)

end Thresholds

section Donor

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {ω : Lift H N} {z : ℂ} {i j : V}
  {p : Thresholds} {bad : Finset (Fin N)} {c f T : ℝ}

/-- The lower bound on the empirical tail coordinate bounds the edge
ratio, even if some individual diagonal entries are small. -/
theorem norm_edge (hu : EntryBound ω z p.U) (h : H.Adj i j)
    (hc : 0 < c) (hi : c ≤ ‖Qvertex ω z i‖) :
    ‖Qedge ω z i j‖ ≤ p.U/c := by
  rw [Qedge, norm_div, norm_neg]
  exact div_le_div₀ p.hU (norm_pairAvg hu h) hc hi

theorem donor_width (hz : 0 < z.im) (h : H.Adj i j) (hs : Regular ω z i j bad p)
    (hr : 0 ≤ p.r) (hcr : p.r < c) (hi : c ≤ ‖Qvertex ω z i‖)
    {x : Fin N} (hx : x ∉ bad) :
    ‖donorValue ω z i j x - Qedge ω z i j‖ ≤ p.width c := by
  have hc := hr.trans_lt hcr
  have he := norm_edge (p := p) hs.entry h hc hi
  have ha : c-p.r ≤ ‖diag ω z i x‖ := by
    have hh := norm_sub_norm_le (Qvertex ω z i) (diag ω z i x)
    rw [norm_sub_rev] at hh
    linarith only [hi, hh, hs.fluct.ain x hx]
  have hb := goodDonor hz h hs.numerator hs.fluct hs.entry x hx
  apply hb.trans
  apply div_le_div₀ _ _ (sub_pos.mpr hcr) ha
  · have hU := p.hU
    have h₀ := p.hb
    positivity
  · exact add_le_add (add_le_add hs.prior le_rfl) (mul_le_mul_of_nonneg_right he hr)

theorem bias_le (h : H.Adj i j) (hs : Regular ω z i j bad p)
    (hr : 0 ≤ p.r) (hM : 0 ≤ p.M) (hcr : p.r < c) (hi : c ≤ ‖Qvertex ω z i‖)
    (hf : fraction bad ≤ f) :
    biasError ω z i j bad p.U p.r p.M (p.width c) ≤ p.bias c f := by
  have hc := hr.trans_lt hcr
  have hU := p.hU
  have hd := p.width_nonneg hr hcr
  have hf₀ : 0 ≤ fraction bad := by unfold fraction; positivity
  have hf' := hf₀.trans hf
  have he := norm_edge (p := p) hs.entry h hc hi
  unfold biasError Thresholds.bias
  apply div_le_div₀ (by positivity) _ hc hi
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul hf
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hM)) (by positivity) hf')
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf (sq_nonneg _))) (by norm_num)

/-- G.mean for the accepted donor average. Renormalizing the truncated
population changes the answer by at most f times the donor width. -/
theorem donor_average (hz : 0 < z.im) (h : H.Adj i j) (hs : Regular ω z i j bad p)
    (hr : 0 ≤ p.r) (hM : 0 ≤ p.M) (hcr : p.r < c) (hi : c ≤ ‖Qvertex ω z i‖)
    (hf : fraction bad ≤ f) (hne : (univ \ bad).Nonempty) :
    ‖donorAvg ω z i j bad - Qedge ω z i j +
      Qedge ω z i j * Qvertex ω z j * edgeR ω z i j‖ ≤
      f*p.width c + p.bias c f := by
  have hd := p.width_nonneg hr hcr
  exact (empiricalDonorAvg hz h hs.numerator hs.fluct hs.entry hr hd hne
    (fun _ hx => donor_width hz h hs hr hcr hi hx)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hf hd) (bias_le h hs hr hM hcr hi hf))

/-- Zero filling is done after centering. The bound is for a uniformly
sampled sheet in the entire fibre, exactly as in the auxiliary draw. -/
theorem donor_tests (hz : 0 < z.im) (h : H.Adj i j) (hs : Regular ω z i j bad p)
    (hr : 0 ≤ p.r) (hM : 0 ≤ p.M) (hcr : p.r < c) (hi : c ≤ ‖Qvertex ω z i‖)
    (hf : fraction bad ≤ f) (hT : ‖edgeR ω z i j‖ ≤ T) :
    (∀ x, ‖population ω z i j bad x‖ ≤ p.width c) ∧
    ‖avg univ (population ω z i j bad)‖ ≤ p.totalBias c f T := by
  have hd := p.width_nonneg hr hcr
  have hg := fun x (hx : x ∉ bad) => donor_width hz h hs hr hcr hi hx
  refine ⟨population_bound (ω := ω) (z := z) (i := i) (j := j) hd hg, ?_⟩
  have ha : avg univ (population ω z i j bad) = mean (population ω z i j bad) := by
    rw [avg, card_univ, mean, div_eq_mul_inv, mul_comm]
  rw [ha]
  have he := norm_edge (p := p) hs.entry h (hr.trans_lt hcr) hi
  apply (population_mean hz h hs.numerator hs.fluct hs.entry hr hd hg hT).trans
  exact add_le_add (bias_le h hs hr hM hcr hi hf)
    (mul_le_mul_of_nonneg_right (mul_le_mul he (norm_Qvertex hs.entry j)
      (norm_nonneg _) ((norm_nonneg _).trans he)) ((norm_nonneg _).trans hT))

end Donor

section Auxiliary

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {ω : Lift H N} {z : ℂ} {i j : V}
  {p : Thresholds} {c f T M κ : ℝ} {r R : ℕ}
  {m : Local.Physical H} {B : Scale.Bands} {ε : ℂ → ℝ}

omit [DecidableRel H.Adj] [NeZero N] in
theorem Rulers.thresholds (u : Rulers m B ε z N p M c f) : 0 ≤ p.r ∧ 0 ≤ p.M := by
  have hU := p.hU
  have hf := u.fpos
  have he := u.εpos
  exact ⟨le_trans (by positivity) u.fluct, le_trans (by positivity) u.global⟩

theorem Rulers.lower (hz : 0 < z.im)
    (hω : (Local.tests ω r m B ε).Omega 1 z) (u : Rulers m B ε z N p M c f) (i : V) :
    c ≤ ‖Qvertex ω z i‖ := by
  have hdir : Local.directed ω m z ≤ Scale.star B z (ε z) := by
    simpa only [one_mul, Local.tests, Continuation.Tests.envelope] using hω.2.1
  have hstar : 0 ≤ Scale.star B z (ε z) := (max₀_nonneg ..).trans hdir
  have hv := Local.vertex_error ω m z hz hstar u.Mpos u.physical hdir u.shift i
  have hh := norm_sub_norm_le (m.vertex z i) (Qvertex ω z i)
  rw [norm_sub_rev] at hh
  have hv' := u.vertex i
  unfold vertexLoss at hv'
  linarith only [hh, hv, hv']

/-- Donor data indexed only by the original geometry radius and edge. -/
def draws (ω : Lift H N) (z : ℂ) (R : ℕ) (i j : V) : Fin N → ℂ :=
  population ω z i j (excludedLabels ω R i)

/-- G.mean from the same deterministic inputs as R.improve. -/
theorem draws_bounds (hz : 0 < z.im) (hp : p.Admissible N) (h : H.Adj i j)
    (hω : (Local.tests ω r m B ε).Omega 1 z) (u : Rulers m B ε z N p M c f)
    (hgeo : ω ∈ barOmega H N R κ) (hr : r+1 ≤ R) (hf : (N : ℝ)^κ / N ≤ f)
    (hb : ∀ x y, ‖Local.localEntry ω r x y z (Qedge ω z)‖ ≤ p.U-ε z)
    (hc : p.r < c) (hT : Local.residue ω z ≤ T) :
    (∀ x, ‖draws ω z R i j x‖ ≤ p.width c) ∧
    ‖avg univ (draws ω z R i j)‖ ≤ p.totalBias c f T := by
  have comp := tree_comparison hgeo hr hf h hb
  have hs := regular_of_omega hz h hp hω u comp
  have hf' : fraction (excludedLabels ω R i) ≤ f := by
    simpa [fraction, div_eq_mul_inv, mul_comm] using comp.count
  exact donor_tests hz h hs u.thresholds.1 u.thresholds.2 hc
    (u.lower hz hω i) hf' ((Local.residue_bound ω z h).trans hT)

variable {ι : Type*} [Fintype ι]
  (tail head : ι → V) (edge : ∀ j, H.Adj (tail j) (head j))

include edge in
/-- One signed coefficient row, including repeated uses of the same type.
The probability space later draws one independent sheet per row entry. -/
theorem signed_row (hz : 0 < z.im) (hp : p.Admissible N)
    (hω : (Local.tests ω r m B ε).Omega 1 z) (u : Rulers m B ε z N p M c f)
    (hgeo : ω ∈ barOmega H N R κ) (hr : r+1 ≤ R) (hf : (N : ℝ)^κ / N ≤ f)
    (hb : ∀ x y, ‖Local.localEntry ω r x y z (Qedge ω z)‖ ≤ p.U-ε z)
    (hc : p.r < c) (hT : Local.residue ω z ≤ T) (w : ι → ℂ) :
    (∀ j x, ‖draws ω z R (tail j) (head j) x‖ ≤ p.width c) ∧
    ‖∑ j, w j * avg univ (draws ω z R (tail j) (head j))‖ ≤
      (∑ j, ‖w j‖) * p.totalBias c f T := by
  have h j := draws_bounds hz hp (edge j) hω u hgeo hr hf hb hc hT
  refine ⟨fun j => (h j).1, ?_⟩
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h j).2 (norm_nonneg _)

include edge in
/-- The actual signed donor tail in G.detect, with every quantity in
the concentration radius expressed in terms of the rulers. -/
theorem signed_draw_tail [DecidableEq ι] (hz : 0 < z.im) (hp : p.Admissible N)
    (hω : (Local.tests ω r m B ε).Omega 1 z) (u : Rulers m B ε z N p M c f)
    (hgeo : ω ∈ barOmega H N R κ) (hr : r+1 ≤ R) (hf : (N : ℝ)^κ / N ≤ f)
    (hb : ∀ x y, ‖Local.localEntry ω r x y z (Qedge ω z)‖ ≤ p.U-ε z)
    (hc : p.r < c) (hT : Local.residue ω z ≤ T) (w : ι → ℂ)
    {t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, ‖w j‖^2 * (p.width c)^2) :
    prob (univ.filter fun x : ι → Fin N =>
      t + (∑ j, ‖w j‖) * p.totalBias c f T <
        ‖∑ j, w j * draws ω z R (tail j) (head j) (x j)‖) ≤
      4 * Real.exp (-(t^2)/(4 * ∑ j, ‖w j‖^2 * (p.width c)^2)) := by
  have hs := signed_row tail head edge hz hp hω u hgeo hr hf hb hc hT w
  exact signed_tail (fun j => draws ω z R (tail j) (head j)) w (fun _ => p.width c)
    ht hD hs.1 hs.2

end Auxiliary
end RandomLift.Residual

namespace RandomLift.Residual.Thresholds

/-- Explicit constants for the two orders of the donor estimates.
Here A bounds r/ε and B bounds b/ε. -/
def widthConstant (U c A B : ℝ) : ℝ := (B+A+U/c*A)/(c/2)

def biasConstant (U M c A B : ℝ) : ℝ :=
  (A*widthConstant U c A B + (U^2+U+U^2+M+U/c*M) + 2*(A^2+M^2)) / c

variable {p : Thresholds} {A B c e f T t K : ℝ}

theorem width_rate (hc : 0 < c) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : p.r ≤ A*e) (hb : p.b ≤ B*e) (hs : p.r ≤ c/2) :
    p.width c ≤ widthConstant p.U c A B * e := by
  have hU := p.hU
  have hd : c/2 ≤ c-p.r := by linarith only [hs]
  unfold width widthConstant
  conv_rhs => rw [div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ (by positivity) hd
  rw [add_mul, add_mul, mul_assoc]
  exact add_le_add (add_le_add hb hr) (mul_le_mul_of_nonneg_left hr (by positivity))

theorem bias_rate (hc : 0 < c) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr₀ : 0 ≤ p.r) (hM : 0 ≤ p.M) (hr : p.r ≤ A*e) (hb : p.b ≤ B*e)
    (hs : p.r ≤ c/2) (hf : f ≤ e^2) :
    p.bias c f ≤ biasConstant p.U p.M c A B * e^2 := by
  have hU := p.hU
  have hd := width_rate hc he hA hB hr hb hs
  have hd₀ := p.width_nonneg hr₀ (show p.r < c by linarith)
  have h₁ : p.r*p.width c ≤ A*widthConstant p.U c A B * e^2 :=
    (mul_le_mul hr hd hd₀ (by positivity)).trans_eq (by ring)
  have h₂ := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ p.U^2+p.U+p.U^2+p.M+p.U/c*p.M by positivity)
  have h₃ := pow_le_pow_left₀ hr₀ hr 2
  have h₄ := mul_le_mul_of_nonneg_right hf (sq_nonneg p.M)
  unfold bias biasConstant
  conv_rhs => rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  linarith only [h₁,h₂,h₃,h₄]

/-- The donor bias inherits the improved residual scale once ε² ≤ t. -/
theorem totalBias_rate (hc : 0 < c) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr₀ : 0 ≤ p.r) (hM : 0 ≤ p.M) (hr : p.r ≤ A*e) (hb : p.b ≤ B*e)
    (hs : p.r ≤ c/2) (hf : f ≤ e^2) (ht : e^2 ≤ t) (hT : T ≤ K*t) :
    p.totalBias c f T ≤
      (biasConstant p.U p.M c A B + p.U/c*p.U*K) * t := by
  have hU := p.hU
  have hbc : 0 ≤ biasConstant p.U p.M c A B := by
    unfold biasConstant widthConstant
    positivity
  rw [totalBias, add_mul, mul_assoc (p.U/c*p.U)]
  exact add_le_add ((bias_rate hc he hA hB hr₀ hM hr hb hs hf).trans
    (mul_le_mul_of_nonneg_left ht hbc)) (mul_le_mul_of_nonneg_left hT (by positivity))

end RandomLift.Residual.Thresholds
