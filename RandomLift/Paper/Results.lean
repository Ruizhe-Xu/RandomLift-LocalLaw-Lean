import RandomLift.Paper.Theorem

/-!
# Formula-level statement of the four main conclusions

All thresholds, all constants in the estimates, and the two probability
measures are explicit. No mesh, switching tests or auxiliary regime
occurs in the statement of local_law_and_delocalization.
-/
noncomputable section
open Filter Finset Matrix
namespace RandomLift.Local
open Scale Continuation

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {m : Physical H} {S : Finset ℝ} {B : Bands}
    {γ β δ J c c₀ C Cℓ : ℝ} {a b₀ N : ℕ}

def powerRate (D : ℕ) (γ β : ℝ) :=
  min (decayExponent D γ β / 6) (1/15)

/-- One statement on a single labelled lift, including every real energy
in the regular set and every positive height above the lower cutoff. -/
def EstimatesOnLift (m : Physical H) (S : Finset ℝ) (B : Bands)
    (γ β δ J : ℝ) (a b₀ : ℕ) (ω : Lift H N) : Prop :=
  let L := lengthScale H.maxDegree N
  let r := localRadius H.maxDegree N γ
  let M := M₀ (Fintype.card V) J
  let α := powerRate H.maxDegree γ β
  (∀ z : ℂ, z.re ∈ energies H.maxDegree δ S → L^b₀ / N ≤ z.im →
    let ε := epsilon B z N L a (height m z) (β^r)
    let εstar := Scale.star B z ε
    (∀ x y, ‖green (adjacency ω) z x y - localGreen ω r x y m z‖ ≤ (1+M)*εstar) ∧
    (∀ i, ‖Qvertex ω z i - m.vertex z i‖ ≤ 2*M^2*Fintype.card V*εstar) ∧
    (z.im ≤ 1 → ∀ x y, ‖green (adjacency ω) z x y - localGreen ω r x y m z‖ ≤
      (1+M)*(3*(4+Real.sqrt M+3))*((N:ℝ)*z.im)^(-α))) ∧
  (∀ E : ℝ, (∀ τ ∈ S, δ ≤ |E-τ|) → ∀ u : Site V N → ℂ,
    adjacency ω *ᵥ u = (E:ℂ) • u → ∑ x, ‖u x‖^2 = 1 →
    ∀ x, ‖u x‖ ≤ Real.sqrt (M+1) * Real.sqrt (L^b₀) / Real.sqrt N)

theorem PaperEvent.explicit {g : Regime N} {ω : Lift H N}
    (can : Canonical H.maxDegree γ β δ a b₀ S B g) (h : PaperEvent g m γ J δ S ω) :
    EstimatesOnLift m S B γ β δ J a b₀ ω := by
  constructor
  · intro z he hu
    have ha : g.d.All z := ⟨by rwa [can.energy], by rwa [g.bottom,can.beq,can.log]⟩
    obtain ⟨hG,hQ⟩ := h.1 z ha
    have hP := h.2.1 z ha
    simp only [Regime.envelope,Regime.eps,Regime.exponent,can.bands,can.log,can.aeq,
      can.tail,can.Teq,can.κeq] at hG hQ hP
    exact ⟨hG,hQ,hP⟩
  · have hu := h.2.2.1
    unfold Separated at hu
    rw [can.beq,can.log] at hu
    exact hu

/-- Main theorem. The integer exponents are fixed before choosing q.
The first probability is conditional on good geometry. The second
uses all labelled lifts and retains the geometric loss. -/
theorem local_law_and_delocalization
    (conn : H.Connected) (deg : ∀ i, 3 ≤ H.degree i)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (reg : Regular m S δ J c) (hc : 0 < c₀)
    (st : BoundedStability m (energies H.maxDegree δ S) B c₀ C) :
    ∃ β Cℓ : ℝ, ∃ a b₀ : ℕ, Parameters H γ J β Cℓ a b₀ ∧ 0 < powerRate H.maxDegree γ β ∧
      ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, ∀ᶠ N : ℕ in atTop,
        let good := goodSet H N γ
        let ok := fun ω : Lift H N => EstimatesOnLift m S B γ β δ J a b₀ ω
        1/2 ≤ liftProb good ∧
        1 - lawConstant H.maxDegree/(N:ℝ)^q ≤ chance good ok ∧
        1 - A*(N:ℝ)^(γ-1) - lawConstant H.maxDegree/(N:ℝ)^q ≤
          liftProb (event good ok) := by
  obtain ⟨β,w,a,b,p,A,hA,h⟩ := random_lift_exists conn deg hγ hγ' reg hc st
  obtain ⟨i⟩ := conn.nonempty
  have hd := (deg i).trans (H.degree_le_maxDegree i)
  have hp := exponent_pos hd hγ (by linarith [p.lower] : 0 < β) p.upper
  refine ⟨β,w,a,b,p,power_exponent_pos hp,A,hA,?_⟩
  intro q
  filter_upwards [h q] with N hN
  obtain ⟨g,can,_,h₀,h₁,h₂⟩ := hN
  refine ⟨h₀,h₁.trans (chance_mono _ (fun _ => PaperEvent.explicit can)),?_⟩
  let ok := fun ω : Lift H N => EstimatesOnLift m S B γ β δ J a b ω
  have hu : event univ (fun ω => ω ∈ goodSet H N γ ∧ PaperEvent g m γ J δ S ω) ⊆
      event (goodSet H N γ) ok := by
    intro ω hω
    obtain ⟨_,hg,hp'⟩ := mem_event.mp hω
    exact mem_event.mpr ⟨hg,PaperEvent.explicit can hp'⟩
  unfold chance at h₂
  rw [card_univ] at h₂
  exact h₂.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu))
    (Nat.cast_nonneg _))

end RandomLift.Local
