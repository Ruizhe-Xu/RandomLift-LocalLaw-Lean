import RandomLift.Full.Consequences

/-! Branch selection and the external stability estimate.
The external premise quantifies over arbitrary weights. It mentions neither
lifts, probabilities, bootstrap events nor an empirical approximation. -/
noncomputable section
open Finset
namespace RandomLift.Local
open Continuation Scale
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ}

def BranchBound (B : Bands) (z : ℂ) (b C u : ℝ) : Prop :=
  u ≤ C*b ∨ (∃ τ ∈ B.edges, u ≤ C * amp b (1/2) ‖z-τ‖) ∨
    ∃ τ ∈ B.cusps, u ≤ C * amp b (2/3) ‖z-τ‖

theorem BranchBound.star_le {B : Bands} {z : ℂ} {b C u : ℝ}
    (h : BranchBound B z b C u) (hb : 0 ≤ b) (hc : 0 ≤ C) :
    u ≤ C * star B z b := by
  rcases h with h|⟨τ,hτ,h⟩|⟨τ,hτ,h⟩
  · exact h.trans (mul_le_mul_of_nonneg_left (star_lower ..) hc)
  · refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
    have h₁ := le_max₀ (fun t : ℝ => amp b (1/2) ‖z-t‖) hτ
    have h₂ := max₀_nonneg B.cusps (fun t : ℝ => amp b (2/3) ‖z-t‖)
    unfold Scale.star; linarith
  · refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
    have h₁ := le_max₀ (fun t : ℝ => amp b (2/3) ‖z-t‖) hτ
    have h₂ := max₀_nonneg B.edges (fun t : ℝ => amp b (1/2) ‖z-t‖)
    unfold Scale.star; linarith

/-- A version of T.stability restricted to balanced, continuously selected
solutions. The longer ray supplies any fixed upper height of the input. -/
def Stability (m : Physical H) (I : Set ℝ) (B : Bands) (c C : ℝ) : Prop :=
  ∀ E ∈ I, ∀ t : ℝ, 0 < t → ∀ b : ℝ, 0 < b → b ≤ c →
  ∀ q : ℝ → Weight V, ∀ v : V → ℂ,
  (∀ i j, ContinuousOn (fun s => q s i j) (Set.Ici t)) →
  (∀ s ≥ t, ∀ i j, ¬H.Adj i j → q s i j = 0) →
  (∀ s ≥ t, ∀ i j, H.Adj i j → q s i j ≠ 0) →
  (∀ s ≥ t, gap (q s) (m.edge (point E s)) ≤ c) →
  (∀ s ≥ t, ∀ i j, H.Adj i j →
    ‖Algebra.residual (q s i j) (point E s) (outgoingExcept (q s) i j)‖ ≤ b) →
  (∀ i, v i ≠ 0) →
  (∀ i, -1/v i = point E t + ∑ j, q t i j) →
  (∀ σ : V → ℂ, (∀ i j, H.Adj i j → σ i = -σ j) →
    ∑ i, σ i * (v i - m.vertex (point E t) i) = 0) →
  BranchBound B (point E t) b C (gap (q t) (m.edge (point E t)))

variable [NeZero N] {m : Physical H} {g : Regime N}
  {L C c : ℝ} {r : ℕ} {ω : Lift H N}

theorem empirical_stability
    (stable : Stability m g.d.I g.B c C) (hC : 0 ≤ C)
    (small : ∀ z, g.d.All z → g.envelope m z ≤ c)
    {E t b : ℝ} (he : E ∈ g.d.I) (ht : g.d.bottom ≤ t) (hb : 0 < b) (hb' : b ≤ c)
    (path : ∀ s ≥ t, Admissible ω r (point E s) ∧
      directed ω m (point E s) ≤ g.envelope m (point E s) ∧ residue ω (point E s) ≤ b) :
    directed ω m (point E t) ≤ C * star g.B (point E t) b := by
  have hp := g.d.hb.trans_le ht
  have hz (s : ℝ) (hs : t ≤ s) : 0 < (point E s).im := by simpa using hp.trans_le hs
  have hyt := hz t le_rfl
  refine BranchBound.star_le (stable E he t hp b hb hb' (fun s => Qedge ω (point E s))
    (Qvertex ω (point E t)) ?_ ?_ ?_ ?_ ?_ (Qvertex_ne_zero ω hyt)
    (empirical_reconstruction ω hyt) ?_) hb.le hC
  · intro i j s hs
    have hpt : Continuous (fun s => point E s) := by unfold point; fun_prop
    exact ((Qedge_continuousAt ω (hz s hs) i j).comp hpt.continuousAt).continuousWithinAt
  · exact fun s _ _ _ h => Qedge_of_nonedge ω _ h
  · exact fun s hs => (path s hs).1.1
  · intro s hs
    exact (path s hs).2.1.trans (small _ (by
      simp only [Domain.All,point_re,point_im]; exact ⟨he,ht.trans hs⟩))
  · exact fun s hs _ _ hij => (residue_bound ω _ hij).trans (path s hs).2.2
  intro σ hσ
  refine bipartite_balance ω hyt hσ ?_ ?_ (m.off _) (m.vdyson _ hyt) (m.edyson _ hyt)
  · intro i hi
    have h := m.vpos _ hyt i
    simp [hi] at h
  · intro i j hij hi
    have h := m.epos _ hyt i j hij
    simp [hi] at h

def Ordered (g : Regime N) (m : Physical H) :=
  ∀ E ∈ g.d.I, ∀ t s, g.d.bottom ≤ t → t ≤ s → g.eps m (point E s) ≤ g.eps m (point E t)

def Starts (g : Regime N) (m : Physical H) (r : ℕ) (ω : Lift H N) (L : ℝ) :=
  ∀ z, g.d.All z → g.d.top z.re ≤ z.im → (g.profile m r ω).Tight L z

def Moves (g : Regime N) (m : Physical H) (r : ℕ) (ω : Lift H N) (L : ℝ) :=
  ∀ z w, g.d.Inside z → g.d.Inside w → ‖z-w‖ ≤ 3*g.d.step →
    (g.profile m r ω).Omega 1 z → (g.profile m r ω).Variation L z w

theorem estimates (hL : 2 ≤ L) (hC : 0 ≤ C) (hsize : 8*C ≤ L)
    (stable : Stability m g.d.I g.B c C)
    (small : ∀ z, g.d.All z → g.envelope m z ≤ c)
    (ord : Ordered g m) (init : Starts g m r ω L) (move : Moves g m r ω L) :
    Tests.Estimates g.d (g.profile m r ω) L C := by
  refine ⟨hL,hC,hsize, fun _ hz => g.eps_pos m hz,
    fun E he t s ht hs _ => ord E he t s ht hs,init,move,?_⟩
  intro E he t ht _ path
  have ha (s : ℝ) (hs : t ≤ s) : g.d.All (point E s) := by
    simp only [Domain.All,point_re,point_im]
    exact ⟨he,ht.trans hs⟩
  have hl : 0 < L := by linarith
  have heps := g.eps_pos m (ha t le_rfl)
  have hsmall : (1/L)^3 * g.eps m (point E t) ≤ c := by
    refine le_trans ?_ ((star_lower ..).trans (small _ (ha t le_rfl)))
    exact mul_le_of_le_one_left heps.le ((Tests.gain_small hL).trans (by norm_num))
  apply empirical_stability (r := r) stable hC small he ht (by
    positivity) hsmall
  intro s hs
  rcases le_total s (g.d.top E) with hu|hu
  · exact path s hs hu
  have hi := init _ (ha s hs) (by simpa using hu)
  have hb := Tests.tight_safe hi hL (g.eps_pos m (ha s hs))
  refine ⟨hi.1, ?_, hb.2.trans (mul_le_mul_of_nonneg_left (ord E he t s ht hs) (by positivity))⟩
  have h : directed ω m (point E s) ≤ g.envelope m (point E s) / 8 := hi.2.1
  linarith [g.env_pos m (ha s hs)]
end RandomLift.Local
