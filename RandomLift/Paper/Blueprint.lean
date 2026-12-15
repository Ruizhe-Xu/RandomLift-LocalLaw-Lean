import RandomLift.Paper.Statement
import RandomLift.Paper.Drawings

/-! The top-level implication, with a named, separately inspectable
construction problem for the collar. -/
noncomputable section
open Filter
namespace RandomLift.Local
open Scale
variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {m : Physical H} {J c γ β δ c₀ C Cℓ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

/-- Green.constructed supplies this family at every admissible z,
with independent donor tests and pointwise matrix inequalities. -/
def CollarConstruction (m : Physical H) (γ β δ Cℓ : ℝ) (a b₀ : ℕ)
    (S : Finset ℝ) (B : Bands) : Prop :=
  ∀ q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
    Canonical H.maxDegree γ β δ a b₀ S B g → drawings g m γ Cℓ q

theorem result_of_collar (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hc : 0 < c₀) (hC : 0 ≤ C)
    (st : Stability m (energies H.maxDegree δ S) B c₀ C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hβ : 1/4 ≤ β) (hβ' : β < 1)
    (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (ha : 12 ≤ a) (hb : 10*a ≤ b₀)
    (collar : CollarConstruction m γ β δ Cℓ a b₀ S B) :
    PaperResult m γ β δ J a b₀ S B := by
  apply result_of_green hd deg reg hc hC st hγ hγ' hβ hβ' hκ ha hb
  intro q
  filter_upwards [collar q, eventually_ge_atTop
    (8*(Fintype.card V)^2*2^(codeWidth H))] with N h hn g can
  exact green_ready hd hγ hγ' can hn (h can)

/-- The unstrengthened target, without a hypothesis for internal geometric
or probabilistic steps. Theorem.lean proves this goal as Local.blueprint. -/
def BlueprintGoal (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ (m : Physical H) (γ δ J c c₀ C : ℝ) (S : Finset ℝ) (B : Bands),
    H.Connected → 3 ≤ H.maxDegree → (∀ i, 3 ≤ H.degree i) →
    0 < δ → 0 < γ → γ < 1 → Regular m S δ J c →
    0 < c₀ → 0 ≤ C → Stability m (energies H.maxDegree δ S) B c₀ C →
    ∃ β : ℝ, ∃ a b₀ : ℕ, 1/4 ≤ β ∧ β < 1 ∧
      2*decayExponent H.maxDegree γ β ≤ 1-γ ∧ 12 ≤ a ∧ 10*a ≤ b₀ ∧
      PaperResult m γ β δ J a b₀ S B

end RandomLift.Local
