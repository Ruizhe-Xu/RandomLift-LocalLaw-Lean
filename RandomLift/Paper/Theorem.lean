import RandomLift.Paper.Builder
import RandomLift.Paper.BoundedStability

/-!
# Local law and eigenvector delocalization for random lifts

The spectral inputs to random_lift are Physical, Regular and
BoundedStability. The constants in front of the errors are uniform
in N, the spectral argument and the polynomial probability exponent.
-/
noncomputable section
open Filter Finset
namespace RandomLift.Local
open Scale Continuation Exposure
variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {m : Physical H} {S : Finset ℝ} {B : Bands}
    {γ β δ J c c₀ C Cℓ : ℝ} {a b₀ : ℕ}

/-- Parameter order P.scales. -/
structure Parameters (H : SimpleGraph V) [DecidableRel H.Adj]
    (γ J β Cℓ : ℝ) (a b₀ : ℕ) : Prop where
  lower : 1/4 ≤ β
  decay : RegularPoint.decay (Fintype.card V) J ≤ β
  upper : β < 1
  compatible : 2*decayExponent H.maxDegree γ β ≤ 1-γ
  width : 3/(-Real.logb ((H.maxDegree-1:ℕ):ℝ) β) ≤ Cℓ
  minimum : 12 ≤ a
  samples : 2*Cℓ+5 ≤ (a:ℝ)
  donors : Cℓ+12 ≤ (a:ℝ)
  height : 10*a ≤ b₀

omit [LinearOrder V] in
theorem parameters_exist (hd : 3 ≤ H.maxDegree)
    (hγ : 0 < γ) (hγ' : γ < 1) (hJ : 1 ≤ J) :
    ∃ β Cℓ : ℝ, ∃ a b₀ : ℕ, Parameters H γ J β Cℓ a b₀ := by
  obtain ⟨b,d,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    exists_parameters hd hγ hγ' (RegularPoint.decay_bounds (Fintype.card V) hJ).2
  exact ⟨b,d,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem Parameters.collar (p : Parameters H γ J β Cℓ a b₀)
    (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hγ : 0 < γ) (hγ' : γ < 1) :
    CollarConstruction m γ β δ Cℓ a b₀ S B :=
  Green.constructed hd deg reg hγ hγ' p.lower p.upper p.decay p.compatible p.width
    p.minimum p.samples p.donors

/-- The per-energy Green step used in the uniform bootstrap. -/
theorem green_probability (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hγ : 0 < γ) (hγ' : γ < 1)
    (p : Parameters H γ J β Cℓ a b₀) (B : Bands) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N}, Canonical H.maxDegree γ β δ a b₀ S B g →
      ∀ z, g.d.Inside z → liftProb (event (goodSet H N γ) (fun ω =>
        (g.profile m (localRadius H.maxDegree N γ) ω).BadG g.L z)) ≤ oneError N q := by
  filter_upwards [p.collar (B:=B) hd deg reg hγ hγ' q,
    eventually_ge_atTop (8*(Fintype.card V)^2*2^(codeWidth H))] with N h hn g can z hz
  letI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le can.pos).ne'⟩
  obtain ⟨w⟩ := green_ready hd hγ hγ' can hn (h can) z hz
  exact (div_le_iff₀ (by positivity : 0 < (Fintype.card (Lift H N) : ℝ))).mpr (w.count hz)

/-- The three conclusions hold on one event. The same A works for every q. -/
def JointLaw (m : Physical H) (γ β δ J : ℝ) (a b₀ : ℕ) (S : Finset ℝ) (B : Bands) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, ∀ᶠ N : ℕ in atTop,
    ∃ g : Regime N, Canonical H.maxDegree γ β δ a b₀ S B g ∧ 0 < g.exponent ∧
      1/2 ≤ liftProb (goodSet H N γ) ∧
      (1 - lawConstant H.maxDegree/(N:ℝ)^q ≤
        chance (goodSet H N γ) (PaperEvent g m γ J δ S)) ∧
      1 - A*(N:ℝ)^(γ-1) - lawConstant H.maxDegree/(N:ℝ)^q ≤
        chance univ (fun ω => ω ∈ goodSet H N γ ∧ PaperEvent g m γ J δ S ω)

theorem JointLaw.paper (h : JointLaw m γ β δ J a b₀ S B) :
    PaperResult m γ β δ J a b₀ S B := by
  obtain ⟨A,hA,ht⟩ := h
  intro q
  refine ⟨A,hA,?_⟩
  filter_upwards [ht q] with N h
  obtain ⟨g,hg,hp,_,h₁,h₂⟩ := h
  exact ⟨g,hg,hp,h₁,h₂⟩

/-- M.quantitative, M.power, M.delocalization and M.full, for every
allowed choice of parameters. The stability premise only involves
a deterministic Dyson problem in the bounded spectral domain. -/
theorem random_lift (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (reg : Regular m S δ J c) (hc : 0 < c₀)
    (st : BoundedStability m (energies H.maxDegree δ S) B c₀ C)
    (p : Parameters H γ J β Cℓ a b₀) :
    JointLaw m γ β δ J a b₀ S B := by
  have h := result_of_collar hd deg reg (lt_min hc (by norm_num : (0:ℝ)<1/4))
    (zero_le_one.trans (le_max_right C 1)) (st.extend hd deg)
    hγ hγ' p.lower p.upper p.compatible p.minimum p.height (p.collar hd deg reg hγ hγ')
  obtain ⟨A,hA,geom⟩ := typical H hd hγ hγ'
  refine ⟨A,hA,?_⟩
  intro q
  obtain ⟨_,_,hq⟩ := h q
  filter_upwards [geom,hq] with N hg hn
  obtain ⟨g,can,hp,ht,_⟩ := hn
  exact ⟨g,can,hp,hg.2,ht,full_law ht (by unfold lawConstant; positivity)
    (probability_inside hg.1)⟩

/-- With no prior choice of the log exponents or the decay parameter. -/
theorem random_lift_exists (hcH : H.Connected) (deg : ∀ i, 3 ≤ H.degree i)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (reg : Regular m S δ J c) (hc : 0 < c₀)
    (st : BoundedStability m (energies H.maxDegree δ S) B c₀ C) :
    ∃ β Cℓ : ℝ, ∃ a b₀ : ℕ, Parameters H γ J β Cℓ a b₀ ∧
      JointLaw m γ β δ J a b₀ S B := by
  obtain ⟨i⟩ := hcH.nonempty
  have hd := (deg i).trans (H.degree_le_maxDegree i)
  obtain ⟨b,d,u,v,hp⟩ := parameters_exist hd hγ hγ' reg.one
  exact ⟨b,d,u,v,hp,random_lift hd deg hγ hγ' reg hc st hp⟩

/-- Discharge the target posed before the construction of the samples. -/
theorem blueprint (H : SimpleGraph V) [DecidableRel H.Adj] : BlueprintGoal H := by
  intro m γ δ J c c₀ C S B hconn _ deg _ hγ hγ' reg hc _ st
  have hb : BoundedStability m (energies H.maxDegree δ S) B c₀ C :=
    fun E hE t ht _ => st E hE t ht
  obtain ⟨b,d,u,v,hp,h⟩ := random_lift_exists hconn deg hγ hγ' reg hc hb
  exact ⟨b,u,v,hp.lower,hp.upper,hp.compatible,hp.minimum,hp.height,h.paper⟩

end RandomLift.Local
