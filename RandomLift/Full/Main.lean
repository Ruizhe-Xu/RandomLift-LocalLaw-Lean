import RandomLift.Full.Transport
import RandomLift.Full.Regularity
import RandomLift.Full.Green
import RandomLift.Typical

/-! Assembly of the finite conditional theorem.
Later modules construct both families of finite witnesses. No assumption
of a local law or of the small probability of either bad event is used. -/
noncomputable section
open Finset
namespace RandomLift.Local
open Continuation Exposure

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {g : Regime N} {m : Physical H} {r : ℕ} {L : ℝ}
  {s : Finset (Lift H N)} {z : ℂ} {δ : ℝ}

/-- The residual witnesses and finite numerical tests for a single z. -/
structure RStep (g : Regime N) (m : Physical H) (r : ℕ) (s : Finset (Lift H N))
    (L δ : ℝ) (z : ℂ) where
  p : Residual.Thresholds
  M : ℝ
  c : ℝ
  f : ℝ
  excluded : Lift H N → V → Finset (Fin N)
  admissible : p.Admissible N
  nonneg : 0 ≤ p.R
  cutoff : p.R ≤ (1/L)^3 * g.eps m z / 2
  rulers : Residual.Rulers m g.B (g.eps m) z N p M c f
  comparison : ∀ ω ∈ s, (g.profile m r ω).Omega 1 z → ∀ i j, H.Adj i j →
    Residual.TreeComparison ω z i j r (excluded ω i) (p.U-g.eps m z) f
  tail : (Fintype.card V : ℝ)^2 * (2 * (1 / (p.k.factorial : ℝ))) ≤ δ

theorem RStep.count (a : RStep g m r s L δ z) (hz : g.d.Inside z) :
    ((event s (fun ω => (g.profile m r ω).BadR L z)).card : ℝ) ≤
      δ * Fintype.card (Lift H N) :=
  (Residual.improve_of_comparison s a.excluded (g.d.hb.trans_le hz.2.1)
    a.admissible a.nonneg a.cutoff a.rulers a.comparison).trans
    (mul_le_mul_of_nonneg_right a.tail (Nat.cast_nonneg _))

/-- The finite switching spaces, frozen witness data and numerical tests for G. -/
structure GStep (g : Regime N) (m : Physical H) (r : ℕ) (s : Finset (Lift H N))
    (L δ : ℝ) (z : ℂ) where
  K : Type
  [fin : Fintype K]
  p : ℝ
  witness : Site V N → Site V N → K → Lift H N → Prop
  cover : ∀ ω ∈ s, (g.profile m r ω).BadG L z → ∀ x y,
    g.eps m z / max 8 L < ‖green (adjacency ω) z x y - localEntry ω r x y z (Qedge ω z)‖ →
      ∃ k, witness x y k ω
  nonneg : 0 ≤ p
  law : ∀ x y k, Green.Law (Green.violation s r m g.B (g.eps m) L z witness x y k)
    (fun ω => green (adjacency ω) z x y)
    (fun ω => localEntry ω r x y z (Qedge ω z)) (g.eps m z / max 8 L) p
  budget : (Fintype.card (Site V N × Site V N × K) : ℝ) * (p/(1/2)) ≤ δ

theorem GStep.count (a : GStep g m r s L δ z) (hz : g.d.Inside z) :
    ((event s (fun ω => (g.profile m r ω).BadG L z)).card : ℝ) ≤
      δ * Fintype.card (Lift H N) := by
  letI := a.fin
  exact Green.improve s r m g.B (g.eps m) L z a.witness a.cover
    (g.eps_pos m ⟨hz.1,hz.2.1⟩).le a.nonneg a.law a.budget

theorem mesh_count (g : Regime N) (hstep : g.d.step = 1/N) :
    (g.d.K:ℝ)+1 ≤ (2*g.d.D+2)*N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h : 0 ≤ 2*g.d.D/g.d.step :=
    div_nonneg (mul_nonneg (by norm_num) g.d.hD) g.d.hd.le
  have hh := Nat.ceil_lt_add_one h
  unfold Domain.K
  rw [hstep, one_div, div_inv_eq_mul] at hh ⊢
  linarith only [hh,hN]

def rate (g : Regime N) (B : ℝ) (q : ℕ) := 2*(2*g.d.D+2)^2*B / (N:ℝ)^q

theorem finite_local_law {M A D R c c₀ C δR δG B : ℝ} {q : ℕ}
    (hs : (Fintype.card (Lift H N) : ℝ) ≤ 2*s.card)
    (hL : 2 ≤ L) (hC : 0 ≤ C) (hsize : 8*C ≤ L)
    (stable : Stability m g.d.I g.B c₀ C)
    (small : ∀ z, g.d.All z → g.envelope m z ≤ c₀)
    (sz : Sizes g m M A D R c L)
    (paths : ∀ ω ∈ s, Paths g m r ω M A D R)
    (init : ∀ ω ∈ s, Starts g m r ω L)
    (res : ∀ z, g.d.Inside z → RStep g m r s L δR z)
    (loc : ∀ z, g.d.Inside z → GStep g m r s L δG z)
    (hδ : 0 ≤ δR+δG) (hB : 0 ≤ B) (budget : δR+δG ≤ B/(N:ℝ)^(q+2))
    (hstep : g.d.step = 1/N) :
    1 - rate g B q ≤ chance s (fun ω => uniform g.d (g.profile m r ω) ∧ Conclusions g m r ω M) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpos : 0 < (Fintype.card (Lift H N) : ℝ) := by positivity
  have hcard : 0 < (s.card : ℝ) := by linarith only [hs,hpos]
  have est (ω : Lift H N) (hω : ω ∈ s) :=
    estimates hL hC hsize stable small (ordered g m sz.deg) (init ω hω) (moves sz (paths ω hω))
  refine le_trans (sub_le_sub_left (power_cost hN (by positivity) (mesh_count g hstep) hB q) 1) ?_
  refine uniform_good hcard hs (by positivity) est
    (fun z hz => (res z hz).count hz) (fun z hz => (loc z hz).count hz) ?_ ?_
    (fun ω hω ok => ⟨ok,consequences (bounds sz (paths ω hω)) ok⟩)
  · rw [← add_mul]; exact mul_nonneg hδ hpos.le
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right budget hpos.le

/-- M.full with the geometry error separately displayed. All samples are
actual, unrestricted labelled lifts in the second probability. -/
theorem finite_joint_law {M A D R c c₀ C δR δG B γ : ℝ} {q R₀ n : ℕ}
    (hd : 3 ≤ H.maxDegree) (hvol : volume H.maxDegree R₀ < N)
    (hn : n*volume H.maxDegree R₀ < N)
    (hγ : (n:ℝ)*(((H.maxDegree+1)*(H.maxDegree-1)^(R₀+R₀):ℕ):ℝ) ≤ (N:ℝ)^γ / 2)
    (half : geometryError (Fintype.card V) H.maxDegree N R₀ n γ ≤ 1/2)
    (hL : 2 ≤ L) (hC : 0 ≤ C) (hsize : 8*C ≤ L)
    (stable : Stability m g.d.I g.B c₀ C)
    (small : ∀ z, g.d.All z → g.envelope m z ≤ c₀)
    (sz : Sizes g m M A D R c L)
    (paths : ∀ ω ∈ barOmega H N R₀ γ, Paths g m r ω M A D R)
    (init : ∀ ω ∈ barOmega H N R₀ γ, Starts g m r ω L)
    (res : ∀ z, g.d.Inside z → RStep g m r (barOmega H N R₀ γ) L δR z)
    (loc : ∀ z, g.d.Inside z → GStep g m r (barOmega H N R₀ γ) L δG z)
    (hδ : 0 ≤ δR+δG) (hB : 0 ≤ B) (budget : δR+δG ≤ B/(N:ℝ)^(q+2))
    (hstep : g.d.step = 1/N) :
    (1 - rate g B q ≤ chance (barOmega H N R₀ γ) (fun ω => uniform g.d (g.profile m r ω) ∧ Conclusions g m r ω M)) ∧
    1 - geometryError (Fintype.card V) H.maxDegree N R₀ n γ - rate g B q ≤
      chance univ (fun ω => ω ∈ barOmega H N R₀ γ ∧ uniform g.d (g.profile m r ω) ∧ Conclusions g m r ω M) := by
  have hgeom := typical_estimate H N R₀ n γ hd hvol hn hγ
  have hs : (Fintype.card (Lift H N) : ℝ) ≤ 2*(barOmega H N R₀ γ).card := by
    linarith only [hgeom,mul_le_mul_of_nonneg_right half
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Lift H N)))]
  have h := finite_local_law hs hL hC hsize stable small sz paths init res loc hδ hB budget hstep
  exact ⟨h,full_law h (by unfold rate; positivity) hgeom⟩
end RandomLift.Local
