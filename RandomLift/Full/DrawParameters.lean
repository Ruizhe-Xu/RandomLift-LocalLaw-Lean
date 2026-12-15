import RandomLift.Full.Separated
import RandomLift.Full.CrossKernel

/-!
# Concrete tests for a fixed collar drawing

The only budget here is numerical. The underlying experiment, the
geometric failure event, the interaction and each signed row are the ones
defined on the actual lift.
-/

noncomputable section
open Finset RandomLift.Sampling RandomLift.Residual
open scoped Classical Matrix.L2OpNorm

namespace RandomLift.Green

variable {V α C : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α]
    {p : Code H N C} {a : α} {r : Groups J → Bool} {ω : Lift H N} {z : ℂ}

structure DrawParameters (p : Code H N C) (a : α) (r : Groups J → Bool)
    (ω : Lift H N) (z : ℂ) where
  F : Finset (V × Fin N)
  R : ℕ
  c : ℝ
  I : ℝ
  φ : ℝ
  b : UniformBounds
  e : ℝ
  L : ℝ
  t : ℝ
  npos : N ≠ 0
  upper : 0 < z.im
  region : p.region ω ⊆ ↑F
  geom : ω ∈ barOmega H N R c
  im_nonneg : 0 ≤ I
  im : ∀ x, (green (adjacency ω) z x x).im ≤ I
  cutoff : 0 < φ
  threshold : 0 < t
  width : 0 < donorVariance a b e
  donors : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L
  budget :
    (Fintype.card (DonorIndex J a) : ℝ) *
      (((N : ℝ)^c + 2 * (F.card + 2 * (Fintype.card (DonorIndex J a) : ℝ))) / N) +
    ((F.card : ℝ)+2 * Fintype.card (DonorIndex J a))^2 * (I/((N:ℝ)*z.im)) / φ^2 +
    Fintype.card (Groups J) * donorCost a b e t ≤ 1/2

namespace DrawParameters
variable (P : DrawParameters p a r ω z)

theorem probability_budget :
    prob (geometricFailure ω P.R r a P.F) + avg univ (energy ω z P.F r a P.φ) +
      Fintype.card (Groups J) * donorCost a P.b P.e P.t ≤ 1/2 := by
  letI : NeZero N := ⟨P.npos⟩
  exact (add_le_add (add_le_add (separated_probability P.geom r a P.F)
    (energy_avg ω z P.F r a P.φ P.upper P.cutoff P.im_nonneg P.im)) le_rfl).trans P.budget

theorem geo (u : DonorIndex J a → Fin N) (h : u ∉ geometricFailure ω P.R r a P.F) :
    u ∈ univ.filter (RawLegal p a r ω) ∧ retained ω P.R r a u :=
  ⟨mem_filter.mpr ⟨mem_univ _,(avoids_failure.mp h).legal P.region⟩,(avoids_failure.mp h).good⟩

/-- G.draw, G.cross and the signed sum determine an instance of G.detect. -/
def tests : CollarTests (DonorIndex J a) (Fin N) (Groups J) :=
  donorTests ω z P.R r a P.b P.e P.L P.t (univ.filter (RawLegal p a r ω))
    (geometricFailure ω P.R r a P.F) (energy ω z P.F r a P.φ) P.geo P.donors
    (energy_nonneg ω z P.F r a P.φ) P.threshold P.width P.probability_budget

theorem legal : P.tests.D = univ.filter (RawLegal p a r ω) := rfl

theorem accept {u : DonorIndex J a → Fin N} (h : u ∈ P.tests.A) :
    Separated ω P.R r a P.F u ∧ energy ω z P.F r a P.φ u ≤ 1 ∧
      ∀ i, ‖rowValue ω z P.R r a u i‖ ≤ P.t + P.b.meanConstant * ((1/P.L)^3*P.e) := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp h).2
  exact ⟨avoids_failure.mp h₁,h₂,h₃⟩

theorem detected :
    1/2 ≤ (P.tests.A.card : ℝ) / P.tests.D.card := by
  letI : NeZero N := ⟨P.npos⟩
  exact P.tests.conditioned

theorem injective {u : DonorIndex J a → Fin N} (h : u ∈ P.tests.A) :
    Function.Injective (position ω P.F r a u) := by
  have hs := (P.accept h).1
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (Subtype.ext he)
  · change x.val = endpoint ω r a u y at he
    exact False.elim (hs.outside y (he ▸ x.property))
  · change endpoint ω r a u x = y.val at he
    exact False.elim (hs.outside x (he.symm ▸ y.property))
  · exact congrArg Sum.inr (hs.distinct he)

theorem interaction {u : DonorIndex J a → Fin N} (h : u ∈ P.tests.A) :
    ‖offBlock ω z P.F r a u‖ ≤ P.φ :=
  accepted_op ω z P.F r a P.cutoff.le (P.accept h).2.1 P.cutoff.ne' (Equiv.refl _)
    (fun _ _ => rfl)

end DrawParameters
end RandomLift.Green

