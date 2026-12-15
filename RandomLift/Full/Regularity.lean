import RandomLift.Full.Improvement

/-!
# Sufficient conditions for the residual improvement

This file separates the scale-only conditions from properties of the
comparison kernels on good neighbourhoods. In particular, invertibility
of mixed two-site blocks follows from scalar algebra and small errors.
-/

noncomputable section
namespace RandomLift.Residual

open Finset RandomLift.Algebra

section Factorial

/-- S.fixed. A finite exponential estimate that does not need Stirling. -/
theorem factorial_cutoff {N k : ℕ} {q : ℝ} (hn : 0 < N) (hk : 1 ≤ k)
    (h : Real.log N * q ≤ ((k : ℝ)-1)*Real.log 2) :
    1 / (k.factorial : ℝ) ≤ (N : ℝ) ^ (-q) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hnat : 2^(k-1) ≤ k.factorial := by
    simpa [Nat.add_sub_of_le hk] using
      (Nat.factorial_mul_pow_le_factorial (m := 1) (n := k-1))
  have he : (N : ℝ)^q ≤ (2 : ℝ)^(k-1) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn', Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.exp_le_exp, Nat.cast_sub hk, Nat.cast_one, mul_comm (Real.log 2)]
    exact h
  rw [Real.rpow_neg hn'.le, ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' q)
    (he.trans (by exact_mod_cast hnat))

/-- R.rare. Any cutoff at least (log N)^a/K, a ≥ 2, gives any prescribed
power saving. This also covers the smaller cubic cutoff from R.cancel. -/
theorem factorial_negligible (q K : ℝ) (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a k : ℕ), 2 ≤ a →
      (Real.log N)^a / K ≤ k → 1 / (k.factorial : ℝ) ≤ (N : ℝ)^(-q) := by
  let L₀ := max 1 (K * (1 + q / Real.log 2))
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (Real.exp L₀)
  refine ⟨N₀, ?_⟩
  intro N hN a k ha hk
  have hn' : Real.exp L₀ < (N : ℝ) := h₀.trans_le (Nat.cast_le.mpr hN)
  have hn : (0 : ℝ) < N := (Real.exp_pos _).trans hn'
  have hlog : L₀ ≤ Real.log N := (Real.lt_log_iff_exp_lt hn).mpr hn' |>.le
  have h1 : 1 ≤ Real.log N := (le_max_left _ _).trans hlog
  have hk' : (Real.log N)^2 / K ≤ k :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ h1 ha) hK.le).trans hk
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (div_pos (by positivity) hK) hk'
  have hscale : K * (1 + q / Real.log 2) ≤ Real.log N := (le_max_right _ _).trans hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : 1 + Real.log N * (q / Real.log 2) ≤ k := by
    apply le_trans _ hk'
    apply (le_div_iff₀ hK).mpr
    have hh := mul_le_mul_of_nonneg_left hscale (show 0 ≤ Real.log N by linarith)
    have hu := mul_le_mul_of_nonneg_right h1 hK.le
    nlinarith only [hh, hu]
  apply factorial_cutoff (by exact_mod_cast hn) (by exact_mod_cast hkpos)
  rw [← mul_div_assoc] at hbound
  exact (div_le_iff₀ hlog2).mp (by linarith only [hbound])

theorem factorial_ceil_six (q : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, ⌈(Real.log N)^6⌉₊ ≤ k →
      1 / (k.factorial : ℝ) ≤ (N : ℝ)^(-q) := by
  obtain ⟨N₀,h⟩ := factorial_negligible q 1 zero_lt_one
  refine ⟨N₀, fun N hN k hk => h N hN 6 k (by decide) ?_⟩
  rw [div_one]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)

end Factorial


section Determinants

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {z : ℂ} {i j : V}
  {p : Thresholds} {bad : Finset (Fin N)}

theorem det_identity (x : Fin N) :
    localDet ω z i j x = -(middle ω z i j x + zeta ω z i j x) := by
  unfold localDet pairDet zeta defect
  ring

theorem det_upper {x : Fin N} (hu : EntryBound ω z p.U)
    (hb : ‖zeta ω z i j x‖ ≤ p.b) :
    ‖localDet ω z i j x‖ ≤ p.U+p.b := by
  rw [det_identity, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (hu _ _) hb)

theorem det_lower {x : Fin N} (hf : Fluct ω z i j bad p.r p.M) (hx : x ∉ bad)
    (hb : ‖zeta ω z i j x‖ ≤ p.b) (hp : p.d + p.r + p.b ≤ ‖pairAvg ω z i j‖) :
    p.d ≤ ‖localDet ω z i j x‖ := by
  have h₁ := norm_sub_norm_le (pairAvg ω z i j) (middle ω z i j x)
  rw [norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le (middle ω z i j x) (-zeta ω z i j x)
  rw [norm_neg, sub_neg_eq_add] at h₂
  rw [det_identity, norm_neg]
  linarith only [hp, hb, hf.bin x hx, h₁, h₂]

def mixingCost (p : Thresholds) : ℝ :=
  p.U*(p.r+p.r) + p.U*(p.r+p.r+p.b) + p.b*(p.U+p.b)

/-- A mixed determinant need not be estimated by perturbing an abstract
matrix. Its numerator differs from an original determinant by a sum of
three scalar product errors. -/
theorem mixed_numerator {x y : Fin N} (hu : EntryBound ω z p.U)
    (hf : Fluct ω z i j bad p.r p.M) (hx : x ∉ bad) (hy : y ∉ bad)
    (hb : ‖zeta ω z i j x‖ ≤ p.b) (hb' : ‖zeta ω z i j y‖ ≤ p.b) :
    ‖(headDiag ω z i j x * diag ω z i y -
      localDet ω z i j x * localDet ω z i j y) - localDet ω z i j x‖ ≤ mixingCost p := by
  let A := diag ω z i
  let B := middle ω z i j
  let C := headDiag ω z i j
  let D := localDet ω z i j
  let Z := zeta ω z i j
  have he : (C x * A y - D x * D y) - D x =
      C x*(A y-A x) + B x*(B x-B y-Z y) - Z x*(B y+Z y) := by
    unfold A B C D Z localDet pairDet zeta defect
    ring
  have hA : ‖A y-A x‖ ≤ p.r + p.r := by
    have hn := norm_sub_le (A y - Qvertex ω z i) (A x - Qvertex ω z i)
    rw [sub_sub_sub_cancel_right] at hn
    exact hn.trans (add_le_add (hf.ain y hy) (hf.ain x hx))
  have hB : ‖B x-B y‖ ≤ p.r + p.r := by
    have hn := norm_sub_le (B x - pairAvg ω z i j) (B y - pairAvg ω z i j)
    rw [sub_sub_sub_cancel_right] at hn
    exact hn.trans (add_le_add (hf.bin x hx) (hf.bin y hy))
  have hBx : ‖B x‖ ≤ p.U := hu _ _
  have hBy : ‖B y‖ ≤ p.U := hu _ _
  have hC : ‖C x‖ ≤ p.U := hu _ _
  change ‖(C x * A y - D x * D y) - D x‖ ≤ _
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hC hA (norm_nonneg _) p.hU)
      (mul_le_mul hBx ((norm_sub_le _ _).trans (add_le_add hB hb')) (norm_nonneg _) p.hU)
  · rw [norm_mul]
    exact mul_le_mul hb ((norm_add_le _ _).trans (add_le_add hBy hb')) (norm_nonneg _) p.hb

theorem mixed_lower {x y : Fin N} (hu : EntryBound ω z p.U)
    (hf : Fluct ω z i j bad p.r p.M) (hx : x ∉ bad) (hy : y ∉ bad)
    (hb : ‖zeta ω z i j x‖ ≤ p.b) (hb' : ‖zeta ω z i j y‖ ≤ p.b)
    (hp : p.d + p.r + p.b ≤ ‖pairAvg ω z i j‖)
    (hs : p.μ*(p.U+p.b)^2 + mixingCost p ≤ p.d) :
    p.μ ≤ ‖(headDiag ω z i j x / localDet ω z i j x) *
      (diag ω z i y / localDet ω z i j y) - 1‖ := by
  have hl := det_lower hf hx hb hp
  have hl' := det_lower hf hy hb' hp
  have hm := mixed_numerator hu hf hx hy hb hb'
  let a := headDiag ω z i j x * diag ω z i y
  let d := localDet ω z i j x * localDet ω z i j y
  have hdn : 0 < ‖d‖ := by
    rw [show d = _ from rfl, norm_mul]
    exact mul_pos (p.hd.trans_le hl) (p.hd.trans_le hl')
  have hd : ‖d‖ ≤ (p.U+p.b)^2 := by
    rw [show d = _ from rfl, norm_mul, sq]
    exact mul_le_mul (det_upper hu hb) (det_upper hu hb') (norm_nonneg _) (add_nonneg p.hU p.hb)
  have hn := norm_sub_norm_le (localDet ω z i j x) (a-d)
  rw [norm_sub_rev (localDet ω z i j x)] at hn
  change ‖(a-d) - localDet ω z i j x‖ ≤ _ at hm
  rw [div_mul_div_comm, div_sub_one (norm_pos_iff.mp hdn), norm_div]
  apply (le_div_iff₀ hdn).mpr
  exact (mul_le_mul_of_nonneg_left hd p.hμ.le).trans
    (by change _ ≤ ‖a-d‖; linarith only [hl,hs,hn,hm])

end Determinants

section Comparison

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {z : ℂ} {i j : V} {p : Thresholds}
  {bad : Finset (Fin N)} {r : ℕ} {m : Local.Physical H}
  {B : Scale.Bands} {ε : ℂ → ℝ} {M c f : ℝ}

/-- Uniformity of the three comparison entries across tree roots.
The comparison values need not be close to a deterministic physical solution. -/
structure TreeComparison (ω : Lift H N) (z : ℂ) (i j : V) (r : ℕ)
    (bad : Finset (Fin N)) (U f : ℝ) : Prop where
  count : (bad.card : ℝ) / N ≤ f
  bound : ∀ x y, ‖Local.localEntry ω r x y z (Qedge ω z)‖ ≤ U
  same : ∀ x, x ∉ bad → ∀ y, y ∉ bad →
    let a := (i,x)
    let b := (j,edgePerm ω i j x)
    let a' := (i,y)
    let b' := (j,edgePerm ω i j y)
    let P := fun u v => Local.localEntry ω r u v z (Qedge ω z)
    P a a = P a' a' ∧ P a b = P a' b' ∧ P b b = P b' b'

/-- The weak entry test and tree uniformity imply the local oscillation
bound on the actual full Green matrix. -/
theorem comparison_oscillation {x y u v : V × Fin N} {e : ℝ}
    (he : Local.discrepancy ω r z ≤ e)
    (hs : Local.localEntry ω r x y z (Qedge ω z) =
      Local.localEntry ω r u v z (Qedge ω z)) :
    ‖green (adjacency ω) z x y - green (adjacency ω) z u v‖ ≤ 2*e := by
  have ha := (Local.discrepancy_bound ω r x y z).trans he
  have hb := (Local.discrepancy_bound ω r u v z).trans he
  rw [hs] at ha
  have hh := (norm_sub_le _ _).trans (add_le_add ha hb)
  rwa [sub_sub_sub_cancel_right, ← two_mul] at hh

theorem comparison_entry {e : ℝ} (he : Local.discrepancy ω r z ≤ e)
    (hc : TreeComparison ω z i j r bad (p.U-e) f) :
    EntryBound ω z p.U := by
  intro x y
  have h := (Local.discrepancy_bound ω r x y z).trans he
  linarith only [h, hc.bound x y,
    norm_sub_norm_le (green (adjacency ω) z x y) (Local.localEntry ω r x y z (Qedge ω z))]

variable [NeZero N]

theorem comparison_fluct {e : ℝ} (h : H.Adj i j) (he : Local.discrepancy ω r z ≤ e)
    (hc : TreeComparison ω z i j r bad (p.U-e) f)
    (hr : 2*e + f*(2*p.U) ≤ p.r) (hM : 2*p.U ≤ p.M) :
    Fluct ω z i j bad p.r p.M := by
  have h₀ : 0 ≤ e := (max₀_nonneg ..).trans he
  have hh : Fluct ω z i j bad (2*e + fraction bad * (2*p.U)) (2*p.U) := by
    apply fluctuations h (comparison_entry he hc) (by positivity)
    · intro x hx y hy
      exact comparison_oscillation he (hc.same x hx y hy).1
    · intro x hx y hy
      exact comparison_oscillation he (hc.same x hx y hy).2.1
    · intro x hx y hy
      exact comparison_oscillation he (hc.same x hx y hy).2.2
  have hf : fraction bad ≤ f := by
    simpa [fraction, div_eq_mul_inv, mul_comm] using hc.count
  have hU := p.hU
  have hn := (add_le_add (le_refl (2*e)) (mul_le_mul_of_nonneg_right hf
    (show 0 ≤ 2*p.U by positivity))).trans hr
  exact ⟨fun x hx => (hh.ain x hx).trans hn, fun x hx => (hh.bin x hx).trans hn,
    fun x hx => (hh.cin x hx).trans hn, fun x hx => (hh.aout x hx).trans hM,
    fun x hx => (hh.bout x hx).trans hM, fun x hx => (hh.cout x hx).trans hM⟩

def vertexLoss (V : Type*) [Fintype V] (M u : ℝ) : ℝ :=
  (2*M^2 * Fintype.card V) * u

def crossUpper (m : Local.Physical H) (z : ℂ) (N : ℕ) (p : Thresholds) (v : ℝ) : ℝ :=
  (p.ν^2)⁻¹ * ((p.m : ℝ)*(p.m-1 : ℝ) / ((N : ℝ)*((N : ℝ)-1)) *
    (4 * ((N : ℝ)/z.im * ∑ l, ((m.vertex z l).im + v))))

/-- All numerical conditions are independent of the random lift. The
constant c is a lower bound after subtracting the indicated errors. -/
structure Rulers (m : Local.Physical H) (B : Scale.Bands) (ε : ℂ → ℝ) (z : ℂ)
    (N : ℕ) (p : Thresholds) (M c f : ℝ) : Prop where
  εpos : 0 ≤ ε z
  Mpos : 0 ≤ M
  cpos : 0 < c
  fpos : 0 ≤ f
  physical : ∀ l, ‖m.vertex z l‖ ≤ M
  vertex : ∀ l, c + vertexLoss V M (Scale.star B z (ε z)) ≤ ‖m.vertex z l‖
  edge : ∀ u v, H.Adj u v → c + Scale.star B z (ε z) ≤ ‖m.edge z u v‖
  shift : M * (Fintype.card V * Scale.star B z (ε z)) ≤ 1/2
  fluct : 2*ε z + f*(2*p.U) ≤ p.r
  global : 2*p.U ≤ p.M
  pointwise : (4*p.U+1)*p.r + p.U*p.U*ε z ≤ p.b
  det : p.d + p.r + p.b ≤ c*c
  mixed : p.μ*(p.U+p.b)^2 + mixingCost p ≤ p.d
  truncation : (p.U^2+p.U+p.U^2)*f ≤ p.t
  sampling : (p.m : ℝ)*f + crossUpper m z N p (vertexLoss V M (Scale.star B z (ε z)))
    + 3*p.b/(p.m*p.t) ≤ 1/2
  division : (4*p.t + 2*(p.r^2 + f*p.M^2)) / (c*c*c) ≤ p.R

omit [NeZero N] in
theorem crossUpper_le (hp : p.Admissible N) (hz : 0 < z.im) {v : ℝ}
    (hv : ∀ l, ‖Qvertex ω z l - m.vertex z l‖ ≤ v) :
    crossCost ω z p.m p.ν ≤ crossUpper m z N p v := by
  have h₁ : (0 : ℝ) ≤ p.m - 1 := sub_nonneg.mpr (by exact_mod_cast p.hm)
  have h₂ : (0 : ℝ) ≤ N - 1 := sub_nonneg.mpr
    (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) hp.sheets))
  unfold crossCost crossUpper wardMass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro l _
  have hh := (Complex.im_le_norm (Qvertex ω z l - m.vertex z l)).trans (hv l)
  rw [Complex.sub_im] at hh
  linarith only [hh]

/-- The weak event, scalar rulers and the local comparison on tree roots
supply every deterministic assumption used by the switching proof. -/
theorem regular_of_omega (hz : 0 < z.im) (h : H.Adj i j) (hp : p.Admissible N)
    (hω : (Local.tests ω r m B ε).Omega 1 z) (u : Rulers m B ε z N p M c f)
    (hc : TreeComparison ω z i j r bad (p.U-ε z) f) :
    Regular ω z i j bad p := by
  have hdir : Local.directed ω m z ≤ Scale.star B z (ε z) := by
    simpa only [one_mul, Local.tests, Continuation.Tests.envelope] using hω.2.1
  have hsum : Local.residue ω z + Local.discrepancy ω r z ≤ ε z := by
    simpa only [one_mul, Local.tests] using hω.2.2
  have hres : ‖edgeR ω z i j‖ ≤ ε z :=
    (Local.residue_bound ω z h).trans
      ((le_add_of_nonneg_right (max₀_nonneg ..)).trans hsum)
  have he : Local.discrepancy ω r z ≤ ε z :=
    (le_add_of_nonneg_left (max₀_nonneg ..)).trans hsum
  have hu := comparison_entry he hc
  have hf := comparison_fluct h he hc u.fluct u.global
  have hstar : 0 ≤ Scale.star B z (ε z) := (max₀_nonneg ..).trans hdir
  have hv : ∀ l, ‖Qvertex ω z l - m.vertex z l‖ ≤
      vertexLoss V M (Scale.star B z (ε z)) :=
    Local.vertex_error ω m z hz hstar u.Mpos u.physical hdir u.shift
  have hvlow (l : V) : c ≤ ‖Qvertex ω z l‖ := by
    have hh := norm_sub_norm_le (m.vertex z l) (Qvertex ω z l)
    rw [norm_sub_rev] at hh
    linarith only [hh, hv l, u.vertex l]
  have helow : c ≤ ‖Qedge ω z i j‖ := by
    have hh := norm_sub_norm_le (m.edge z i j) (Qedge ω z i j)
    rw [norm_sub_rev] at hh
    linarith only [hh, (Local.directed_bound ω m z i j).trans hdir, u.edge i j h]
  have hclow : c*c ≤ ‖pairAvg ω z i j‖ := by
    rw [pairAvg_eq ω hz i j, norm_mul, norm_neg]
    exact mul_le_mul (hvlow i) helow u.cpos.le (norm_nonneg _)
  have hn : pairAvg ω z i j ≠ 0 :=
    norm_pos_iff.mp ((mul_pos u.cpos u.cpos).trans_le hclow)
  have hprior : (4*p.U+1)*p.r + ‖pairAvg ω z i j‖*‖Qvertex ω z j‖*‖edgeR ω z i j‖ ≤ p.b :=
    (add_le_add le_rfl (mul_le_mul
      (mul_le_mul (norm_pairAvg hu h) (norm_Qvertex hu j) (norm_nonneg _) p.hU)
      hres (norm_nonneg _) (mul_nonneg p.hU p.hU))).trans u.pointwise
  have hgood (x : Fin N) (hx : x ∉ bad) : ‖zeta ω z i j x‖ ≤ p.b :=
    (goodDefect hz h hn hf hu x hx).trans hprior
  have hmargin := u.det.trans hclow
  refine ⟨hu, hf, hn, hprior, fun x hx => det_lower hf hx (hgood x hx) hmargin,
    fun x hx y hy => mixed_lower hu hf hx hy (hgood x hx) (hgood y hy) hmargin u.mixed,
    ?_, ?_, ?_⟩
  · have hU := p.hU
    exact (mul_le_mul_of_nonneg_left hc.count (by positivity)).trans u.truncation
  · rw [mul_div_assoc]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc.count (by positivity))
      (crossUpper_le hp hz hv)) le_rfl).trans u.sampling
  · have hfrac : fraction bad ≤ f := by
      simpa [fraction, div_eq_mul_inv, mul_comm] using hc.count
    have ht := p.ht
    have h₀ := u.fpos
    have hc₀ := u.cpos
    apply le_trans _ u.division
    apply div_le_div₀ (by positivity) _ (by positivity)
      (mul_le_mul hclow (hvlow j) hc₀.le (norm_nonneg _))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))) (by norm_num))

/-- Complete finite residual estimate with graph-independent rulers.
No deterministic bound on compressed inverses or on rematched graphs is
required in the hypotheses. -/
theorem improve_of_comparison {L : ℝ}
    (s : Finset (Lift H N)) (excluded : Lift H N → V → Finset (Fin N))
    (hz : 0 < z.im) (hp : p.Admissible N) (hR : 0 ≤ p.R) (ht : p.R ≤ (1/L)^3 * ε z / 2)
    (u : Rulers m B ε z N p M c f)
    (hc : ∀ η ∈ s, (Local.tests η r m B ε).Omega 1 z → ∀ i j, H.Adj i j →
      TreeComparison η z i j r (excluded η i) (p.U-ε z) f) :
    ((Continuation.event s (fun η => (Local.tests η r m B ε).BadR L z)).card : ℝ) ≤
      (Fintype.card V : ℝ)^2 * (2 * (1 / (p.k.factorial : ℝ))) * Fintype.card (Lift H N) :=
  improve_all s r m B ε excluded hz hp hR ht fun η hη hω i j h =>
    regular_of_omega hz h hp hω u (hc η hη hω i j h)

end Comparison

end RandomLift.Residual
