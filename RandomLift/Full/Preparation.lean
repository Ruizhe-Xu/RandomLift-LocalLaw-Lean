import RandomLift.Full.Main
import RandomLift.Full.HighDyson
import RandomLift.Full.Parameters
import RandomLift.Full.TreeComparison
import RandomLift.Full.ResidualScales

/-! Specialise the start and residual witnesses to the prescribed radius.
No infinite cover identifications and no tree isomorphisms are assumed. -/
noncomputable section
namespace RandomLift.Local
open Continuation Scale Exposure WalkSeries
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {g : Regime N} {m : Physical H} {ω : Lift H N}
  {r R₀ : ℕ} {M C D R c L γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

def startConstant (n d : ℝ) :=
  8*(1+n)*(80*d^2) + 2*(2*(1+n)^2+n)*(80*d^2) + 16*(80*d^2)

omit [NeZero N] [DecidableRel H.Adj] in
theorem Canonical.startSize {d n : ℕ} (can : Canonical d γ β δ a b₀ S B g)
    (hβ : 1/4 ≤ β) (hL : 1 ≤ L) (hL' : L ≤ g.L) (hA : startConstant n d ≤ L)
    {z : ℂ} (hz : 1 ≤ ‖z‖) (hz' : g.d.All z) :
    StartSize n d β (localRadius d N γ) z L (g.eps m z) := by
  have hN : 0 < (N:ℝ) := zero_lt_one.trans_le can.pos
  have h₁ := g.hL
  have ha := can.amin
  have hbase : g.L ≤ (N:ℝ)^g.κ := by
    exact le_trans (by simpa using pow_le_pow_right₀ h₁ (by omega : 1 ≤ 5*a)) can.absorb5
  have htail : β^localRadius d N γ ≤ 4/g.L := by
    have h := g.tail_bound
    rw [can.tail,can.Teq,Real.rpow_neg hN.le,← div_eq_mul_inv] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) g.log_pos hbase)
  have hpow : L^4 ≤ L^(3*g.a) := pow_le_pow_right₀ hL (by rw [can.aeq]; omega)
  have hlin : L ≤ L^(3*g.a) :=
    le_trans (by simpa using pow_le_pow_right₀ hL (by norm_num : 1 ≤ 4)) hpow
  have hA₁ : 8*(1+(n:ℝ))*(80*d^2) ≤ L := by
    unfold startConstant at hA
    nlinarith only [hA,show 0 ≤ 2*(2*(1+(n:ℝ))^2+n)*(80*(d:ℝ)^2) by positivity,
      show 0 ≤ 16*(80*(d:ℝ)^2) by positivity]
  have hA₂ : 2*(2*(1+(n:ℝ))^2+n)*(80*d^2) ≤ L := by
    unfold startConstant at hA
    linarith only [hA,show 0 ≤ 8*(1+(n:ℝ))*(80*(d:ℝ)^2) by positivity,
      show 0 ≤ 16*(80*(d:ℝ)^2) by positivity]
  have hA₃ : 16*(80*(d:ℝ)^2) ≤ L := by
    unfold startConstant at hA
    linarith only [hA,show 0 ≤ 8*(1+(n:ℝ))*(80*(d:ℝ)^2) by positivity,
      show 0 ≤ 2*(2*(1+(n:ℝ))^2+n)*(80*(d:ℝ)^2) by positivity]
  refine StartSize.of_scale (a := g.a) hz (pow_le_pow_left₀ (by norm_num) hβ _) (zero_lt_one.trans_le hL)
    ?_ ?_ ?_ (hA₃.trans hlin)
  · rw [← can.tail]
    unfold Regime.eps epsilon
    refine mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hL) hL' _) ?_ g.ht (pow_nonneg g.log_pos.le _)
    have hi := g.d.hb.trans_le hz'.2
    exact le_trans (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (le_add_of_nonneg_right (by positivity))) (raw_lower ..)
  · refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ g.log_pos]
    linarith only [hA₁,hL']
  · refine le_trans ?_ hpow
    have hmul := mul_le_mul_of_nonneg_left hA₂ (pow_nonneg (zero_le_one.trans hL) 3)
    linarith only [hmul]

omit [NeZero N] [LinearOrder V] in
theorem Canonical.high (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (hd : 3 ≤ H.maxDegree) {z : ℂ} (hz : g.d.All z) (ht : g.d.top z.re ≤ z.im) :
    High H z H.maxDegree ∧ 6 ≤ ‖z‖ := by
  have he := g.d.rangeI z.re hz.1
  rw [can.degree] at he
  rw [can.top] at ht
  have hlarge := cap_large (abs_le.mpr he) ht
  have h₃ : (3:ℝ) ≤ H.maxDegree := by exact_mod_cast hd
  exact ⟨⟨by linarith,fun x => Nat.cast_le.mpr (H.degree_le_maxDegree x),hlarge⟩,by linarith⟩

theorem Canonical.starts (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (hd : 3 ≤ H.maxDegree) (hβ : 1/4 ≤ β) (hκ : 2*g.κ ≤ 1-γ)
    (hL : 1 ≤ L) (hL' : L ≤ g.L) (hA : startConstant (Fintype.card V) H.maxDegree ≤ L)
    (hω : ω ∈ barOmega H N (typicalRadius H.maxDegree N γ) γ)
    (deg : ∀ i, 3 ≤ H.degree i) :
    Starts g m (localRadius H.maxDegree N γ) ω L := by
  intro z hz ht
  have hN := zero_lt_one.trans_le can.pos
  have hnum : (N:ℝ)^γ ≤ (N:ℝ)*β^localRadius H.maxDegree N γ := by
    rw [← can.tail]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left can.lower hN.le)
    have h : (N:ℝ)^(1 + -g.κ) = (N:ℝ)*(N:ℝ)^(-g.κ) := by
      rw [Real.rpow_add hN,Real.rpow_one]
    rw [← h]
    exact Real.rpow_le_rpow_of_exponent_le can.pos (by linarith [g.hκ])
  obtain ⟨hh,hs⟩ := can.high hd hz ht
  have hr := can.rsize
  exact direct_start (g.d.hb.trans_le hz.2) (by exact_mod_cast hd) deg hh hω (by omega)
    (pow_le_pow_left₀ (by norm_num) hβ _) hnum
    (can.startSize hβ hL hL' hA (by linarith) hz)

/-- No random conditions appear in this list of residual scale tests. -/
structure ResidualSize (g : Regime N) (m : Physical H) (L γ M c U δR : ℝ) (z : ℂ) where
  p : Residual.Thresholds
  admissible : p.Admissible N
  nonneg : 0 ≤ p.R
  cutoff : p.R ≤ (1/L)^3 * g.eps m z / 2
  size : Residual.ScalarTests p g m z M c ((N:ℝ)^γ/N)
  majorant : 2*U ≤ p.U - g.eps m z
  tail : (Fintype.card V : ℝ)^2 * (2 * (1 / (p.k.factorial : ℝ))) ≤ δR

def residualStep {U δR : ℝ} {z : ℂ} (hz : g.d.Inside z) (hr : r+1 ≤ R₀)
    (sz : Sizes g m M C D R c L)
    (paths : ∀ ω ∈ barOmega H N R₀ γ, Paths g m r ω M C D R)
    (ub : ∀ ω (hω : ω ∈ barOmega H N R₀ γ) x y,
      ((paths ω hω).data z hz).W x y x y ≤ U)
    (param : ResidualSize g m L γ M c U δR z) :
    RStep g m r (barOmega H N R₀ γ) L δR z where
  p := param.p
  M := M
  c := c
  f := (N:ℝ)^γ/N
  excluded := fun ω => Residual.excludedLabels ω R₀
  admissible := param.admissible
  nonneg := param.nonneg
  cutoff := param.cutoff
  rulers := Residual.rulers_of_sizes param.admissible hz sz param.size
  tail := param.tail
  comparison := by
    intro ω hω ok i j hij
    apply Residual.tree_comparison hω hr le_rfl hij
    intro x y
    have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
    have hu : directed ω m z ≤ 1*g.envelope m z := ok.2.1
    have ht := size_test sz ha (by linarith only [hu,g.env_pos m ha] :
      directed ω m z ≤ 3*g.envelope m z)
    have hc := (((paths ω hω).data z hz).compare (g.d.hb.trans_le ha.2) sz.Mpos sz.Cpos ht x y).2 x y
    exact hc.trans ((mul_le_mul_of_nonneg_left (ub ω hω x y) (by norm_num : (0:ℝ) ≤ 2)).trans
      param.majorant)

end RandomLift.Local
