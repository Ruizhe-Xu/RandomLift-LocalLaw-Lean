import RandomLift.Full.Preparation
import RandomLift.Full.Witnesses

/-!
# The residual step for canonical regimes

The constants and the threshold on N are uniform in the spectral parameter.
All remaining inputs concern the base graph, the physical solution and the
canonical deterministic regime.
-/

noncomputable section
open Filter Finset

namespace RandomLift.Local

open Scale Residual

/-- The fixed-point probability dominates the directed type count, with
one spare power of N. The change of logarithm base is explicit. -/
theorem residual_tail {D : ℕ} (hd : 3 ≤ D) (v q : ℕ) :
    ∀ᶠ N : ℕ in atTop, (v : ℝ)^2 * (2 * (1 / (⌈lengthScale D N ^ 2⌉₊.factorial : ℝ))) ≤
      1 / (N : ℝ)^(q+2) := by
  have hlog := Real.log_pos (branching_gt hd)
  obtain ⟨n₀,h₀⟩ := factorial_negligible ((q+3 : ℕ) : ℝ)
    ((Real.log ((D-1 : ℕ) : ℝ))^2) (by positivity)
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1,
    eventually_ge_atTop (v^2*2)] with N hn hn' hv
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn'
  have hv' : (v : ℝ)^2*2 ≤ N := by exact_mod_cast hv
  have hh := h₀ N hn 2 ⌈lengthScale D N ^ 2⌉₊ (by decide) (by
    rw [← div_pow]
    exact Nat.le_ceil _)
  rw [Real.rpow_neg hN.le, Real.rpow_natCast, ← one_div] at hh
  rw [← mul_assoc]
  apply (mul_le_mul hv' hh (by positivity) hN.le).trans_eq
  rw [show q+3 = q+2+1 by omega, pow_succ]
  field_simp
  ring

variable {V : Type*} [LinearOrder V] [Fintype V]
  {H : SimpleGraph V} [DecidableRel H.Adj]

/-- R.improve. No additional numerical witness has to be provided for the
residual argument in a canonical regime. -/
theorem eventually_residual_size (hd : 3 ≤ H.maxDegree)
    (γ β δ : ℝ) (a b₀ : ℕ) (S : Finset ℝ) (B : Bands) (m : Physical H)
    (q : ℕ) {U M c : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → 2*g.κ ≤ 1-γ →
      (∀ z, g.d.All z → ∀ i, ‖m.vertex z i‖ ≤ M) →
      ∀ z, g.d.Inside z →
        Nonempty (ResidualSize g m g.L γ M c U (1 / (N:ℝ)^(q+2)) z) := by
  let b : UniformBounds := ⟨2*U+1,c,by positivity,hc⟩
  filter_upwards [(lengthScale_growth hd).eventually (b.eventually_small (lossFactor V M)),
    (lengthScale_growth hd).eventually (eventually_ge_atTop (7 + Real.sqrt M)),
    lengthScale_absorb hd 7 (by norm_num : (0:ℝ) < 1),
    residual_tail hd (Fintype.card V) q] with N hsmall hlarge hsize htail
  intro g can hκ hv z hz
  have hN := zero_lt_one.trans_le can.pos
  haveI : NeZero N := ⟨by exact_mod_cast hN.ne'⟩
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have hL := g.log_pos
  have ham := can.amin
  rw [← can.log] at hsmall hlarge hsize htail
  rw [Real.rpow_one] at hsize
  have hf : (N : ℝ)^γ/N ≤ (g.eps m z)^2 := by
    have hh := can.geometry_le_eps_sq (by rwa [← can.κeq]) ha m
    rwa [Real.rpow_sub hN, Real.rpow_one] at hh
  have he : g.eps m z ≤ (1/g.L)^5 := by
    apply (can.eps_upper ha (hv z ha) hM).trans
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    apply (mul_le_mul_of_nonneg_right hlarge (pow_nonneg hL.le 5)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ g.hL (by omega)
  obtain ⟨p,hp,ht,hu,_,hk,hpos,hR⟩ :=
    b.witnesses hsmall ha (by rwa [can.aeq]) hsize he (by positivity) hf
  refine ⟨⟨p,hp,hpos,hR.le,ht,?_,?_⟩⟩
  · rw [hu]
    change 2*U ≤ 2*U+1 - g.eps m z
    have he' := he.trans (pow_le_one₀ (by positivity)
      (div_le_one_of_le₀ g.hL hL.le))
    linarith only [he']
  · rwa [hk]

end RandomLift.Local
