import RandomLift.Full.DomainInputs
import RandomLift.Full.ResidualReady

/-! Asymptotic theorem in the prescribed regime. The Green
switching construction is isolated from the Dyson hypotheses, and is not
assumed anywhere in the residual estimate. -/
noncomputable section
open Filter Finset
namespace RandomLift.Local
open Continuation Scale Exposure
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {g : Regime N} {m : Physical H}
  {J c γ β δ c₀ C : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

def goodSet (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) (γ : ℝ) :=
  barOmega H N (typicalRadius H.maxDegree N γ) γ

def result (g : Regime N) (m : Physical H) (γ J : ℝ) (ω : Lift H N) :=
  uniform g.d (g.profile m (localRadius H.maxDegree N γ) ω) ∧
  Conclusions g m (localRadius H.maxDegree N γ) ω (M₀ (Fintype.card V) J)

def oneError (N q : ℕ) : ℝ := 1/(N:ℝ)^(q+2)

def residualTests (g : Regime N) (m : Physical H) (γ : ℝ) (q : ℕ) : Prop :=
  ∀ z, g.d.Inside z → Nonempty
    (RStep g m (localRadius H.maxDegree N γ) (goodSet H N γ) g.L (oneError N q) z)

def greenTests (g : Regime N) (m : Physical H) (γ : ℝ) (q : ℕ) : Prop :=
  ∀ z, g.d.Inside z → Nonempty
    (GStep g m (localRadius H.maxDegree N γ) (goodSet H N γ) g.L (oneError N q) z)

/-- R.improve in the asymptotic regime, before using any G-step information. -/
theorem residual_ready (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (a b₀ : ℕ) (B : Bands) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N}, Canonical H.maxDegree γ β δ a b₀ S B g →
      residualTests g m γ q := by
  have hh := const_order (Fintype.card V) reg.one
  have hu := (zero_le_one.trans reg.one).trans hh.1
  have hm := hu.trans hh.2.1
  filter_upwards [reg.eventually (γ := γ) (β := β) (a := a) (b₀ := b₀) (B := B) hd deg,
    eventually_residual_size hd γ β δ a b₀ S B m q hu hm reg.pos] with N hsz hp g can
  letI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le can.pos).ne'⟩
  have hκ' : 2*g.κ ≤ 1-γ := by rwa [can.κeq]
  have p := hp can hκ' (reg.sizes deg can).vertex
  have he := reg.comparisons hd deg can
  choose paths ub using he
  intro z hz
  obtain ⟨w⟩ := p z hz
  have hh' := can.rsize
  exact ⟨residualStep hz (by omega) (hsz can) paths
    (fun ω hω => ub ω hω z hz) w⟩

theorem residual_probability (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (a b₀ : ℕ) (B : Bands) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N}, Canonical H.maxDegree γ β δ a b₀ S B g →
      ∀ z, g.d.Inside z → liftProb (event (goodSet H N γ) (fun ω =>
        (g.profile m (localRadius H.maxDegree N γ) ω).BadR g.L z)) ≤ oneError N q := by
  filter_upwards [residual_ready hd deg reg hκ a b₀ B q] with N h g can z hz
  letI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le can.pos).ne'⟩
  obtain ⟨p⟩ := h can z hz
  exact (div_le_iff₀ (by positivity : 0 < (Fintype.card (Lift H N) : ℝ))).mpr (p.count hz)

theorem probability_half {s : Finset (Lift H N)} (h : 1/2 ≤ liftProb s) :
    (Fintype.card (Lift H N) : ℝ) ≤ 2*s.card := by
  have hp : 0 < (Fintype.card (Lift H N) : ℝ) := by positivity
  linarith only [(le_div_iff₀ hp).mp h]

theorem probability_inside {s : Finset (Lift H N)} {e : ℝ} (h : liftProb sᶜ ≤ e) :
    (1-e) * (Fintype.card (Lift H N) : ℝ) ≤ s.card := by
  have hp : 0 < (Fintype.card (Lift H N) : ℝ) := by positivity
  have hh : (s.card : ℝ) + sᶜ.card = Fintype.card (Lift H N) := by
    exact_mod_cast card_add_card_compl s
  linarith only [(div_le_iff₀ hp).mp h,hh]

def lawConstant (D : ℕ) : ℝ := 2*(2*(D:ℝ)+2)^2*2

/-- For every q, both probabilities follow for every sufficiently large N
from a family of single-energy switching data. Constants are independent
of N, z and the graph. No probability estimate is a premise of greenTests. -/
theorem reduction (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hc : 0 < c₀) (hC : 0 ≤ C)
    (st : Stability m (energies H.maxDegree δ S) B c₀ C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hβ : 1/4 ≤ β)
    (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (a b₀ q : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → greenTests g m γ q →
      (1 - lawConstant H.maxDegree/(N:ℝ)^q ≤ chance (goodSet H N γ) (result g m γ J)) ∧
      1 - A*(N:ℝ)^(γ-1) - lawConstant H.maxDegree/(N:ℝ)^q ≤
        chance univ (fun ω => ω ∈ goodSet H N γ ∧ result g m γ J ω) := by
  obtain ⟨A,hA,hgeom⟩ := typical H hd hγ hγ'
  refine ⟨A,hA,?_⟩
  let M := M₀ (Fintype.card V) J
  have hh := const_order (Fintype.card V) reg.one
  have hm : 0 ≤ M := (zero_le_one.trans reg.one).trans (hh.1.trans hh.2.1)
  have hlim := lengthScale_growth hd
  filter_upwards [hgeom, residual_ready hd deg reg hκ a b₀ B q,
    reg.eventually (γ := γ) (β := β) (a := a) (b₀ := b₀) (B := B) hd deg,
    hlim.eventually (eventually_ge_atTop (2:ℝ)),
    hlim.eventually (eventually_ge_atTop (8*C)),
    hlim.eventually (eventually_ge_atTop (startConstant (Fintype.card V) H.maxDegree)),
    hlim.eventually (eventually_ge_atTop (3*(7+Real.sqrt M)/c₀))]
    with N hg hr hs hL₀ hL₁ hL₂ hL₃ g can green
  letI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le can.pos).ne'⟩
  rw [← can.log] at hL₀ hL₁ hL₂ hL₃
  have hκ' : 2*g.κ ≤ 1-γ := by rwa [can.κeq]
  have hs' : Stability m g.d.I g.B c₀ C := by rwa [can.energy,can.bands]
  have small (z : ℂ) (hz : g.d.All z) : g.envelope m z ≤ c₀ := by
    refine (can.envelope_upper hz ((reg.sizes deg can).vertex z hz) hm).trans ?_
    have hl : g.L ≤ g.L^8 := le_self_pow₀ g.hL (by decide)
    rw [div_le_iff₀ (pow_pos g.log_pos _),mul_comm c₀]
    exact (div_le_iff₀ hc).mp (hL₃.trans hl)
  have init (ω : Lift H N) (hω : ω ∈ goodSet H N γ) :=
    can.starts (m := m) hd hβ hκ' g.hL le_rfl hL₂ hω deg
  have paths (ω : Lift H N) (hω : ω ∈ goodSet H N γ) :=
    (reg.comparisons hd deg can ω hω).choose
  have hb : oneError N q + oneError N q ≤ 2/(N:ℝ)^(q+2) := by
    unfold oneError; rw [← add_div]; norm_num
  have hv := finite_local_law (probability_half hg.2) hL₀ hC hL₁ hs' small (hs can) paths init
    (fun z hz => (hr can z hz).some) (fun z hz => (green z hz).some)
    (by unfold oneError; positivity) (by norm_num) hb can.step
  have he : rate g 2 q = lawConstant H.maxDegree/(N:ℝ)^q := by
    rw [rate,can.degree]; rfl
  rw [he] at hv
  exact ⟨hv, full_law hv (by unfold lawConstant; positivity) (probability_inside hg.1)⟩

end RandomLift.Local
