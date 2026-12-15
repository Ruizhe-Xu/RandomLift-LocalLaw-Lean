import RandomLift.Full.DonorBias
import RandomLift.Full.Transport

/-!
# Explicit scalar bounds for residual sampling

We express the interaction budget in terms of the logarithm, and show
which residual scale inequalities remain after using the physical bounds
already available in the continuation theorem.
-/

noncomputable section

namespace RandomLift.Residual
open Local Scale Finset

section Scalar

theorem cross_numeric {n m η ν S C h : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hη : 0 < η) (hν : 0 < ν) (hC : 0 ≤ C) (hh : 0 ≤ h) (hS : S ≤ C*h) :
    (ν^2)⁻¹ * (m*(m-1)/(n*(n-1)) * (4 * (n/η*S))) ≤
      8*C * (m^2*(h/(n*η))) / ν^2 := by
  have hn' : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  have hm' : 0 ≤ m := by linarith
  have hm₁ : 0 ≤ m-1 := by linarith
  have hfrac : m*(m-1)/(n*(n-1)) ≤ 2*m^2/n^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h₁ : m*(m-1) ≤ m^2 := by nlinarith
    have h₂ : n^2 ≤ 2*(n*(n-1)) := by nlinarith
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ (ν^2)⁻¹ * (m*(m-1)/(n*(n-1)) * (4 * (n/η*(C*h)))) := by
      gcongr
    _ ≤ (ν^2)⁻¹ * (2*m^2/n^2 * (4 * (n/η*(C*h)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

theorem cross_phi {n m ν s u v L : ℝ} {a : ℕ}
    (hn : 0 < n) (hm : 0 ≤ m) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hL : 0 < L) (hsize : m ≤ L^a) (hν : phi L a s n u v ≤ ν) :
    m^2*((s+v+u)/n) ≤ ν^2/L^2 := by
  have hp : 0 ≤ phi L a s n u v := by unfold phi; positivity
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans _ (pow_le_pow_left₀ hp hν 2)
  rw [phi, pow_succ, mul_pow, Real.sq_sqrt (by positivity)]
  have hq := pow_le_pow_left₀ hm hsize 2
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
    (show 0 ≤ (s+v+u)/n by positivity)) (sq_nonneg L))
  exact le_of_eq (by ring)

end Scalar

section Regime

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
  {N : ℕ} [NeZero N] {g : Regime N} {m : Physical H} {p : Thresholds}
  {z : ℂ} {M : ℝ}

def lossFactor (V : Type*) [Fintype V] (M : ℝ) : ℝ :=
  Fintype.card V * (1 + 2*M^2*Fintype.card V)

def interactionScale (g : Regime N) (m : Physical H) (z : ℂ) : ℝ :=
  phi g.L g.a (height m z) (N*z.im) (g.eps m z) (g.envelope m z)

/-- R.cross at the logarithmic interaction scale of the blueprint. -/
theorem cross_log (hp : p.Admissible N) (hz : g.d.All z)
    (hsize : (p.m : ℝ) ≤ g.L^g.a) (hν : interactionScale g m z ≤ p.ν) :
    crossUpper m z N p (vertexLoss V M (g.envelope m z)) ≤ 8 * lossFactor V M / g.L^2 := by
  have hs : 0 ≤ height m z := max₀_nonneg ..
  have hu := (g.eps_pos m hz).le
  have hv := (g.env_pos m hz).le
  have hη := g.d.hb.trans_le hz.2
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hp.sheets
  have hm : (1:ℝ) ≤ p.m := by exact_mod_cast p.hm
  have hF : 0 ≤ lossFactor V M := by unfold lossFactor; positivity
  have hS : ∑ l, ((m.vertex z l).im + vertexLoss V M (g.envelope m z)) ≤
      lossFactor V M * (height m z + g.envelope m z + g.eps m z) := by
    unfold lossFactor
    rw [mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro l _
    have hh : (m.vertex z l).im ≤ height m z :=
      (le_abs_self _).trans (le_max₀ (fun x => |(m.vertex z x).im|) (mem_univ l))
    have hC : 0 ≤ 2*M^2*Fintype.card V := by positivity
    unfold vertexLoss
    rw [card_univ]
    linarith only [hh, hv, hu, mul_nonneg hC (add_nonneg hs hu)]
  have h₁ := cross_numeric hN hm hη p.hν hF (add_nonneg (add_nonneg hs hv) hu) hS
  have h₂ := cross_phi (n := N*z.im) (ν := p.ν)
    (by positivity) (Nat.cast_nonneg _) hs hu hv g.log_pos hsize hν
  have hν' := p.hν
  have hL := g.log_pos
  exact h₁.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 8 * lossFactor V M by positivity)) (sq_nonneg _)).trans_eq
    (by field_simp; ring))


variable [DecidableRel H.Adj] {D C R c L f : ℝ}

/-- The numerical conditions left after inserting the physical bounds
and the logarithmic interaction estimate. They contain no graph sample,
no sum over a fibre and no inverse matrix. -/
structure ScalarTests (p : Thresholds) (g : Regime N) (m : Physical H) (z : ℂ)
    (M c f : ℝ) : Prop where
  fpos : 0 ≤ f
  size : (p.m : ℝ) ≤ g.L^g.a
  interaction : interactionScale g m z ≤ p.ν
  fluct : 2*g.eps m z + f*(2*p.U) ≤ p.r
  global : 2*p.U ≤ p.M
  pointwise : (4*p.U+1)*p.r + p.U*p.U*g.eps m z ≤ p.b
  det : p.d + p.r + p.b ≤ c*c
  mixed : p.μ*(p.U+p.b)^2 + mixingCost p ≤ p.d
  truncation : (p.U^2+p.U+p.U^2)*f ≤ p.t
  sampling : (p.m : ℝ)*f + 8*lossFactor V M/g.L^2 + 3*p.b/(p.m*p.t) ≤ 1/2
  division : (4*p.t + 2*(p.r^2 + f*p.M^2)) / (c*c*c) ≤ p.R

theorem rulers_of_sizes (hp : p.Admissible N) (hz : g.d.Inside z)
    (s : Sizes g m M C D R c L) (u : ScalarTests p g m z M c f) :
    Rulers m g.B (g.eps m) z N p M c f := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  refine ⟨(g.eps_pos m ha).le, s.Mpos, s.cpos, u.fpos, s.vertex z ha, ?_, ?_,
    s.shift _ ha, u.fluct, u.global, u.pointwise, u.det, u.mixed, u.truncation, ?_, u.division⟩
  · intro i
    apply le_trans _ (s.vlo z hz i)
    change c + vertexLoss V M (g.envelope m z) ≤ _
    unfold vertexLoss
    linarith only [s.cpos,s.vertexLoss z hz]
  · intro i j h
    apply le_trans _ (s.elo z hz i j h)
    change c + g.envelope m z ≤ _
    linarith only [s.cpos,s.close z hz]
  · exact (add_le_add (add_le_add le_rfl
      (cross_log hp ha u.size u.interaction)) le_rfl).trans u.sampling

end Regime
end RandomLift.Residual
