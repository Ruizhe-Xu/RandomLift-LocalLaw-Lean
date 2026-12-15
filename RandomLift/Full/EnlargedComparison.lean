import RandomLift.Full.OriginalShell
import RandomLift.Full.RemoteBudget
import RandomLift.Full.ReturnGeometry

/-!
# B.compare for the entire enlarged collar

Each close pair lies in a single connected component. For this pair the
ambient-ball comparison applies to that component alone. The inverse on
the other component has no effect. Distant pairs use the exponential
bound directly.
-/

noncomputable section
open SimpleGraph RandomLift.Sampling
open scoped Classical

namespace RandomLift.Local
open Scale

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N R k ℓ : ℕ} {g : Regime N} {z : ℂ} {m : Physical H} {ω : Lift H N}
    {J c γ β δ η : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}
    {U : Set (Site V N)}

/-- Both components, with their original edges and padding. -/
theorem collar_estimate [NeZero N] {L M C K W ε : ℝ}
    (he : Core.Enclosed ω k ℓ U) (hR : 3*k+1 ≤ R) (hω : ω ∈ barOmega H N R η)
    (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hL : 1 ≤ L)
    (hβ : 0 < β) (hW : 0 ≤ W)
    (hq : ∀ i j, H.Adj i j → ‖Qedge ω z i j‖ ≤ W)
    (had : ∀ i j, H.Adj i j → Qedge ω z i j ≠ 0)
    (hs : perturbation ω m z (24*k) *
      (pathLength (24*k) * pathCut C K * (pathMass L M K/4)) ≤ 1/2)
    (cost : ∀ n : ℕ, n ≤ 2 → 2 * (residue ω z * pathTotal (24*k) L M K) +
      remoteCost n H.maxDegree k W L K β ≤ ε) :
    let T := collarSet ω U ℓ
    let A := frozen (restrict ω T) (Qedge ω z) z
    IsUnit A ∧ ∀ u ∈ T, ∀ v ∈ T,
      ‖localEntry ω k u v z (Qedge ω z) - A⁻¹ u v‖ ≤ ε := by
  let T := collarSet ω U ℓ
  obtain ⟨hd,hc⟩ := he.geometry (restrict_adj ω T)
  have hg : Realm ω (restrict ω T) (24*k) :=
    ⟨fun _ _ h => h.2.2, fun i j => (hd i j).trans (by omega),hc⟩
  have hunit := (hg.exponential hz reg hβ hs).1
  refine ⟨hunit,?_⟩
  intro u hu v hv
  by_cases hn : v ∈ ball (liftGraph ω) u (2*k+1)
  · obtain ⟨A,ha,hx,hy,hsub,hclose⟩ := component_piece he hu hv hn
    obtain ⟨hunit',hpair⟩ := near_comparison ha (Nat.le_succ ℓ)
      (restrict_adj ω (collarSet ω A ℓ)) hx hy hn hz reg hβ hW hq had hs cost
    rw [component_inverse hsub hclose hx hy hunit hunit']
    exact hpair
  · exact (far_comparison hg hR hω hn hz reg hL hβ hW hs cost).2

/-- Incorporate the discrepancy on the original lift, with constants
from the canonical scale estimates. -/
theorem enlarged_comparison [NeZero N]
    (he : Core.Enclosed ω (localRadius H.maxDegree N γ) ℓ U)
    (hR : 3*localRadius H.maxDegree N γ+1 ≤ R) (hω : ω ∈ barOmega H N R η)
    (reg : Regular m S δ J c) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hbad : (g.profile m (localRadius H.maxDegree N γ) ω).BadG g.L z)
    (cost : ReturnCost H.maxDegree (Fintype.card V) J β g.L)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β) :
    let T := collarSet ω U ℓ
    let A := frozen (restrict ω T) (Qedge ω z) z
    IsUnit A ∧ ∀ u ∈ T, ∀ v ∈ T,
      ‖green (adjacency ω) z u v - A⁻¹ u v‖ ≤ 2*g.eps m z := by
  obtain ⟨_,_,_,_,_,_,_,hreg,hL,hb,hB,hq,had,hs,hc⟩ :=
    return_estimates reg can sz hz hbad cost hβ
  obtain ⟨hu,hcmp⟩ := collar_estimate he hR hω (g.d.hb.trans_le hz.2.1) hreg hL hb
    hB hq had hs hc
  refine ⟨hu,?_⟩
  intro u hu v hv
  let k := localRadius H.maxDegree N γ
  have hl : residue ω z + discrepancy ω k z ≤ 1 * g.eps m z := hbad.1.2.2
  rw [one_mul] at hl
  have hd : discrepancy ω k z ≤ g.eps m z :=
    (le_add_of_nonneg_left (show 0 ≤ residue ω z from max₀_nonneg _ _)).trans hl
  have hm := (discrepancy_bound ω k u v z).trans hd
  have hε := (g.eps_pos m ⟨hz.1,hz.2.1⟩).le
  have he : g.eps m z / g.L / 16 ≤ g.eps m z :=
    (div_le_self (div_nonneg hε g.log_pos.le) (by norm_num : (1:ℝ) ≤ 16)).trans
      (div_le_self hε g.hL)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hm ((hcmp _ hu _ hv).trans he))

end RandomLift.Local

namespace RandomLift.Green.Sites
open Local Scale

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N R ℓ : ℕ}
    {I : PosEdge H → Type} [∀ e, Fintype (I e)]
    [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots I α N} {r : Groups I → Bool}
    {x y : Site V N} {m : Physical H} {U : Set (Site V N)} {g : Regime N}
    {J c γ β δ η : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

theorem canonical_enlarged [NeZero N] (P : Sites κ ν ω s r x y)
    (he : Core.Enclosed ω (localRadius H.maxDegree N γ) ℓ U)
    (hr : Set.range P.augment = collarSet ω U ℓ)
    (hR : 3*localRadius H.maxDegree N γ+1 ≤ R) (hω : ω ∈ barOmega H N R η)
    (reg : Local.Regular m S δ J c) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hbad : (g.profile m (localRadius H.maxDegree N γ) ω).BadG g.L z)
    (cost : ReturnCost H.maxDegree (Fintype.card V) J β g.L)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β) :
    IsUnit (frozen P.enlarged (Qedge ω z) z) ∧
      ∀ u ∈ Set.range P.augment, ∀ v ∈ Set.range P.augment,
      ‖green (adjacency ω) z u v - (frozen P.enlarged (Qedge ω z) z)⁻¹ u v‖ ≤ 2*g.eps m z := by
  change IsUnit (frozen (Local.restrict ω (Set.range P.augment)) (Qedge ω z) z) ∧
    ∀ u ∈ Set.range P.augment, ∀ v ∈ Set.range P.augment, ‖green (adjacency ω) z u v -
      (frozen (Local.restrict ω (Set.range P.augment)) (Qedge ω z) z)⁻¹ u v‖ ≤ 2*g.eps m z
  rw [hr]
  exact enlarged_comparison he hR hω reg can sz hz hbad cost hβ

end RandomLift.Green.Sites
end
