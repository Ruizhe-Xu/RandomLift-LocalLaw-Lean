import RandomLift.Full.ReturnGeometry
import RandomLift.Full.RemoteBudget

/-!
# The frozen comparison on a canonical returning chart

Only the local geometry is read on the returning lift. The weights and
the empirical error are read on the original lift. Internal preservation
identifies the two collars before the comparison.
-/

noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace RandomLift.Green.Sites
open Local Sampling Sampling.Core Scale

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {I : PosEdge H → Type} [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)]
    [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω τ : Lift H N} {z : ℂ} {s : Slots I α N} {r : Groups I → Bool}
    {x y : Site V N} {m : Physical H}
    {U : Set (Site V N)} {g : Regime N} {R ℓ : ℕ}
    {J c γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

theorem canonical_return [NeZero N] (P : Sites κ ν ω s r x y)
    (hR : 12 * localRadius H.maxDegree N γ ≤ R) (ht : τ ∈ barOmega H N R γ)
    (hℓ : ℓ + 2 ≤ localRadius H.maxDegree N γ)
    (he : Realizes (liftGraph τ) x y (localRadius H.maxDegree N γ) U)
    (hcore : Set.range P.core = collarSet ω U ℓ)
    (hin : Internal ω τ (collarSet ω U ℓ))
    (reg : Local.Regular m S δ J c) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hbad : (g.profile m (localRadius H.maxDegree N γ) ω).BadG g.L z)
    (cost : ReturnCost H.maxDegree (Fintype.card V) J β g.L)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β) :
    ‖localEntry τ (localRadius H.maxDegree N γ) x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤
      g.eps m z / g.L / 16 := by
  let k := localRadius H.maxDegree N γ
  have hz₀ := g.d.hb.trans_le hz.2.1
  have hT (u v) : P.inside.Adj u v ↔ u ∈ collarSet τ U ℓ ∧
      v ∈ collarSet τ U ℓ ∧ (liftGraph τ).Adj u v := by
    rw [hin.collar_eq]
    change (u ∈ Set.range P.core ∧ v ∈ Set.range P.core ∧ (liftGraph ω).Adj u v) ↔ _
    rw [hcore]
    exact and_congr_right (fun hu => and_congr_right (fun hv => hin _ hu _ hv))
  obtain ⟨_,_,_,_,_,_,_,hreg,hL,hb,hB,hq,had,hs,hc⟩ := return_estimates reg can sz hz hbad cost hβ
  suffices h : IsUnit (frozen P.inside (Qedge ω z) z) ∧
      ‖localEntry τ k x y z (Qedge ω z) - (frozen P.inside (Qedge ω z) z)⁻¹ x y‖ ≤
        g.eps m z / g.L / 16 by
    rw [P.frozen_inverse hz₀ h.1]
    exact h.2
  by_cases hn : y ∈ ball (liftGraph τ) x (2*k+1)
  · have ha := he.near_ambient hR ht hℓ hn
    have hx : x ∈ collarSet τ U ℓ := by rw [hin.collar_eq,← hcore]; exact ⟨P.u,P.start⟩
    have hy : y ∈ collarSet τ U ℓ := by rw [hin.collar_eq,← hcore]; exact ⟨P.t,P.finish⟩
    exact near_comparison ha (Nat.le_succ _) hT hx hy hn hz₀ hreg hb hB hq had hs hc
  · obtain ⟨hd,ht'⟩ := (he.enclosed hR ht hℓ).geometry hT
    have hp : Realm τ P.inside (24*k) :=
      ⟨fun i j h => ((hT i j).mp h).2.2,fun i j => (hd i j).trans (by unfold k; omega),ht'⟩
    exact far_comparison hp (by unfold k; omega) ht hn hz₀ hreg hL hb hB hs hc

end RandomLift.Green.Sites
