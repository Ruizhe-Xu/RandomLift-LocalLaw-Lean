import RandomLift.Paper.Asymptotic

/-! Precise statement of the research target, with explicit powers and events.
The sole mathematical inputs from outside the paper are the physical branch,
its regularity and stability. The proof of the target and proofs of its
conditional reductions are distinguished. -/
noncomputable section
open Filter Matrix Finset
namespace RandomLift.Local
open Continuation Scale

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {g : Regime N} {m : Physical H} {ω : Lift H N}
    {J c γ β δ c₀ C : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

def Separated (g : Regime N) (ω : Lift H N) (S : Finset ℝ) (δ M : ℝ) : Prop :=
  ∀ E : ℝ, (∀ τ ∈ S, δ ≤ |E-τ|) → ∀ u : Site V N → ℂ,
    adjacency ω *ᵥ u = (E:ℂ) • u → ∑ x, ‖u x‖^2 = 1 →
    ∀ x, ‖u x‖ ≤ Real.sqrt (M+1) * Real.sqrt (g.L^g.b) / Real.sqrt N

def PaperEvent (g : Regime N) (m : Physical H) (γ J δ : ℝ) (S : Finset ℝ)
    (ω : Lift H N) : Prop :=
  let M := M₀ (Fintype.card V) J
  let r := localRadius H.maxDegree N γ
  Quantitative g m r ω M ∧ PowerLaw g m r ω M ∧ Separated g ω S δ M ∧
    uniform g.d (g.profile m r ω)

theorem paper_event (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (h : result g m γ J ω) : PaperEvent g m γ J δ S ω := by
  refine ⟨h.2.1,h.2.2.1,?_,h.1⟩
  exact fun _ hδ _ he hu x => separated_eigenvectors can.energy h.2.2.2 hδ he hu x

theorem chance_mono {Ω : Type*} (s : Finset Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : chance s P ≤ chance s Q := by
  have hs : event s P ⊆ event s Q := by
    intro ω hw
    obtain ⟨h₁,h₂⟩ := mem_event.mp hw
    exact mem_event.mpr ⟨h₁,h _ h₂⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _)

/-- Conclusion of M.quantitative, M.power, M.delocalization and M.full.
The witness g has exactly the prescribed mesh, cap, weights and exponents.
One event suffices for the two estimates and for all separated eigenvectors. -/
def PaperResult (m : Physical H) (γ β δ J : ℝ) (a b₀ : ℕ) (S : Finset ℝ) (B : Bands) : Prop :=
  ∀ q : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
    ∃ g : Regime N, Canonical H.maxDegree γ β δ a b₀ S B g ∧ 0 < g.exponent ∧
      (1 - lawConstant H.maxDegree/(N:ℝ)^q ≤
        chance (goodSet H N γ) (PaperEvent g m γ J δ S)) ∧
      1 - A*(N:ℝ)^(γ-1) - lawConstant H.maxDegree/(N:ℝ)^q ≤
        chance univ (fun ω => ω ∈ goodSet H N γ ∧ PaperEvent g m γ J δ S ω)

theorem result_of_green (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hc : 0 < c₀) (hC : 0 ≤ C)
    (st : Stability m (energies H.maxDegree δ S) B c₀ C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hβ : 1/4 ≤ β) (hβ' : β < 1)
    (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (ha : 12 ≤ a) (hb : 10*a ≤ b₀)
    (green : ∀ q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → greenTests g m γ q) :
    PaperResult m γ β δ J a b₀ S B := by
  intro q
  obtain ⟨A,hA,h⟩ := reduction hd deg reg hc hC st hγ hγ' hβ hκ a b₀ q
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_canonical hd hγ hγ' hβ hβ' ha hb δ S B,green q] with N hu hcan ht
  obtain ⟨g,can⟩ := hcan
  obtain ⟨h₁,h₂⟩ := hu can (ht can)
  exact ⟨g,can,power_exponent_pos g.hκ,
    h₁.trans (chance_mono _ fun _ => paper_event can),
    h₂.trans (chance_mono _ fun _ hω => ⟨hω.1,paper_event can hω.2⟩)⟩

end RandomLift.Local
