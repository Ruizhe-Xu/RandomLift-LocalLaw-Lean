import RandomLift.Full.Paths
import RandomLift.Full.Transport
import RandomLift.Full.HighDyson
import RandomLift.Full.Spectrum

/-!
# Supplying the physical estimates to the continuation argument

The pointwise constants may use a different scale c at every z. Uniformity
is needed only for the remaining five real constants.
-/
noncomputable section
namespace RandomLift.Local
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ}

/-- On the one-cycle event the two-point data are obtained simultaneously
for the entire circular domain. Above the cap the large-modulus Dyson bound
supplies the remaining initial estimate. -/
theorem pathBridge (g : Regime N) (m : Physical H) (r : ℕ) (ω : Lift H N)
    {F M C β K : ℝ} (data : ∀ z, g.d.Inside z → ∃ c, Constants m z c F M C β K)
    (one : 1 ≤ pathMass F M K) (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (top : g.d.top = cap H.maxDegree) (degree : g.d.D = H.maxDegree)
    {R : ℕ} (hr : 3*r+1 ≤ R)
    (hg : ∀ a, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) a R))) :
    ∃ p : Paths g m r ω (pathMass F M K) (pathCut C K) (pathLength r) (pathTotal r F M K),
      ∀ z (hz : g.d.Inside z) x y, (p.data z hz).W x y x y ≤ pathBound F K := by
  have build (z : ℂ) (hz : g.d.Inside z) :=
    buildPaths ω r m (g.d.hb.trans_le hz.2.1) (data z hz).choose_spec hr hg
  have high : ∀ z, g.d.All z → g.d.top z.re ≤ z.im →
      WalkSeries.High H z H.maxDegree ∧ 2 ≤ ‖z‖ ∧ ∀ i j, ‖m.edge z i j‖ ≤ 1/2 := by
    intro z hz ht
    have he := g.d.rangeI z.re hz.1
    rw [degree] at he
    rw [top] at ht
    have hlarge := cap_large (abs_le.mpr he) ht
    have h₃ : (3:ℝ) ≤ H.maxDegree := by exact_mod_cast hd
    have hH : WalkSeries.High H z H.maxDegree :=
      ⟨by linarith,fun i => Nat.cast_le.mpr (H.degree_le_maxDegree i),hlarge⟩
    refine ⟨hH,by linarith,fun i j => ?_⟩
    exact (m.large_modulus (g.d.hb.trans_le hz.2) h₃ deg hH i j).trans
      ((div_le_iff₀ hH.zpos).mpr (by linarith))
  let p : Paths g m r ω (pathMass F M K) (pathCut C K) (pathLength r) (pathTotal r F M K) :=
    ⟨fun z hz => (build z hz).choose,fun z hz => (build z hz).choose_spec.2,one,high⟩
  exact ⟨p,fun z hz => (build z hz).choose_spec.1⟩

end RandomLift.Local

